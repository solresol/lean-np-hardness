import LeanNPHardness.RawSATToThreeSATRangeSize

/-!
# Binary output size for a single clause on distinct variables

Dense renaming assigns positions in source order. Sorting the original names
only in the size proof compares their total frame cost with that of the range.
Among the output links, polarity affects the frame length only at position zero.
-/

namespace LeanNPHardness
open CNF BinaryNatLists

namespace CNF.Formula

/-- In one clause on distinct names, the dense variables are precisely its positions. -/
theorem denseRename_vars_singleton_of_nodup (c : Clause ℕ) (h : c.vars.Nodup) :
    (Formula.denseRename [c]).vars = List.range c.length := by
  have dict : Formula.variableDictionary [c] = c.vars := by
    simpa only [variableDictionary, vars, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] using h.dedup
  rw [denseRename, vars_rename]
  simp only [vars, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change c.vars.map (fun x => (variableDictionary [c]).idxOf x) = _
  rw [dict]
  apply List.ext_getElem (by simp [Clause.vars])
  intro i hi _
  rw [List.getElem_map, List.getElem_range]
  exact h.idxOf_getElem i (by simpa using hi)

private theorem sorted_range_cost (w : ℕ → ℕ) (hw : Monotone w) (xs : List ℕ)
    (hs : xs.Pairwise (· < ·)) (i : ℕ) (lo : ∀ x ∈ xs, i ≤ x) :
    ((List.range' i xs.length).map w).sum ≤ (xs.map w).sum := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp hs
    have hx := lo x List.mem_cons_self
    have rest := ih tail (i + 1) (fun y hy => by have := head y hy; omega)
    simpa only [List.length_cons, List.range'_succ, List.map_cons, List.sum_cons] using
      Nat.add_le_add (hw hx) rest

/-- At fixed width, the consecutive positive clause minimizes the source bit count
among single clauses whose variable names are distinct. -/
theorem encode_positiveRange_length_le_singleton (c : Clause ℕ) (h : c.vars.Nodup) :
    (positiveRange c.length).encode.length ≤ (Formula.encode [c]).length := by
  let w := fun i => natWireSize (2 * i)
  have perm := List.mergeSort_perm c.vars (· ≤ ·)
  have sorted := List.sortedLE_mergeSort (l := c.vars)
  have bound := sorted_range_cost w (fun _ _ hij => natWireSize_mono (Nat.mul_le_mul_left 2 hij))
    _ (sorted.sortedLT_of_nodup (perm.nodup_iff.mpr h)).pairwise 0 (fun _ _ => Nat.zero_le _)
  rw [← List.range_eq_range', perm.length_eq, (perm.map w).sum_nat] at bound
  have signs := List.sum_le_sum (l := c) (f := fun l => w l.var)
    (g := fun l => natWireSize l.toNat) (fun l _ => by
      apply natWireSize_mono
      cases l <;> simp [Literal.var, Literal.toNat])
  simp only [Clause.vars, List.length_map, List.map_map, Function.comp_def] at bound
  rw [encode_positiveRange_length, encode_length, encodedSize_eq]
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Clause.encodedSize, show natWireSize 1 = 3 from rfl]
  dsimp only [w] at bound signs
  omega

end CNF.Formula

namespace CNF.Clause

/-- The negative sign on dense index zero changes its packed code from zero to one,
adding one payload bit and one length-prefix bit. -/
def firstSignExtra : Clause ℕ → ℕ
  | .negative _ :: _ => 2
  | _ => 0

private theorem firstSignExtra_rename (c : Clause ℕ) (f : ℕ → ℕ) :
    firstSignExtra (c.map (Literal.rename f)) = firstSignExtra c := by
  cases c with
  | nil => rfl
  | cons l ls => cases l <;> rfl

end CNF.Clause

namespace CNF.Chain

private theorem negative_frame (x : ℕ) :
    natWireSize (2 * x + 1) = natWireSize (2 * x) + (if x = 0 then 2 else 0) := by
  by_cases hx : x = 0
  · subst x; rfl
  · have digits (b : Bool) : (Nat.bit b x).size = x.size + 1 :=
      Nat.size_bit (by rw [Nat.bit_val]; omega)
    have neg := digits true
    have pos := digits false
    simp only [Nat.bit_val, Bool.toNat_true, Bool.toNat_false, Nat.add_zero] at neg pos
    simp [natWireSize, encodeNat_length_eq_size, hx, neg, pos]

private theorem positional_chain_size (p i : ℕ) (c : Clause ℕ)
    (positions : c.vars = List.range' i c.length) :
    ((chain p c).map Clause.encodedSize).sum =
      ((chain p ((List.range' i c.length).map Literal.positive)).map Clause.encodedSize).sum +
        (if i = 0 then c.firstSignExtra else 0) := by
  induction c generalizing p i with
  | nil => simp [chain, Clause.firstSignExtra]
  | cons l ls ih =>
    simp only [Clause.vars, List.map_cons, List.length_cons, List.range'_succ,
      List.cons.injEq] at positions
    have rest := ih (p + 2) (i + 1) positions.2
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_zero] at rest
    simp only [List.length_cons, List.range'_succ, List.map_cons, chain, List.sum_cons, rest]
    cases l with
    | positive x =>
      have name : x = i := positions.1
      subst x
      simp [Clause.firstSignExtra]
    | negative x =>
      have name : x = i := positions.1
      subst x
      simp only [Clause.encodedSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Literal.double, Literal.toNat, Clause.firstSignExtra]
      rw [negative_frame (2 * i)]
      by_cases hi : i = 0 <;> simp [hi]
      omega

end CNF.Chain

namespace MachineAdapters.RawCNF

/-- At fixed width, the raw output length depends only on the sign of the first
literal when the names are distinct. The empty clause incurs no sign cost. -/
theorem toExactThree_distinct_length_eq (c : Clause ℕ) (h : c.vars.Nodup) :
    (toExactThree (Formula.encode [c])).length =
      (toExactThree (Formula.positiveRange c.length).encode).length + c.firstSignExtra := by
  let d : Clause ℕ := c.map (Literal.rename (Formula.denseIndex [c]))
  have dense : (Formula.denseRename [c]) = [d] := rfl
  have pos := Formula.denseRename_vars_singleton_of_nodup c h
  rw [dense] at pos
  have positions : d.vars = List.range c.length := by simpa [Formula.vars] using pos
  have len : d.length = c.length := List.length_map _
  have links := Chain.positional_chain_size 3 0 d (by rwa [len, ← List.range_eq_range'])
  rw [len, ← List.range_eq_range', ite_eq_left rfl, Clause.firstSignExtra_rename] at links
  rw [toExactThree_encode, toExactThree_encode, Formula.denseRename_positiveRange, dense,
    Formula.encode_length, Formula.encode_length, Formula.encodedSize_eq, Formula.encodedSize_eq]
  simp only [Chain.chainThree_length, Formula.positiveRange, Formula.vars, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Clause.vars, List.length_map, List.length_range,
    List.length_cons, List.length_nil, len]
  simp only [Chain.chainThree, Chain.out, Chain.block, List.map_append, List.sum_append_nat,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_map, List.length_range,
    len, show 1 + 2 = 3 from rfl, links]
  omega

/-- Every nonempty single clause on distinct names has raw exact-three output length
at most 25 times its original binary input length. -/
theorem toExactThree_distinct_length_le (c : Clause ℕ) (h : c.vars.Nodup) (hc : c ≠ []) :
    (toExactThree (Formula.encode [c])).length ≤ 25 * (Formula.encode [c]).length := by
  rw [toExactThree_distinct_length_eq c h]
  have input := Formula.encode_positiveRange_length_le_singleton c h
  cases c with
  | nil => exact (hc rfl).elim
  | cons l ls =>
    have sign : Clause.firstSignExtra (l :: ls) ≤ 2 := by cases l <;> simp [Clause.firstSignExtra]
    have rangeBound := toExactThree_positiveRange_length_add_two_le ls.length
    dsimp only at rangeBound
    simp only [List.length_cons] at input ⊢
    omega

/-- A factor of 35 also covers the empty clause. -/
theorem toExactThree_distinct_length_le_all (c : Clause ℕ) (h : c.vars.Nodup) :
    (toExactThree (Formula.encode [c])).length ≤ 35 * (Formula.encode [c]).length := by
  by_cases hc : c = []
  · subst c
    simpa only [Formula.positiveRange, List.range_zero, List.map_nil] using
      toExactThree_positiveRange_length_le_all 0
  · have := toExactThree_distinct_length_le c h hc
    omega

end MachineAdapters.RawCNF
end LeanNPHardness
