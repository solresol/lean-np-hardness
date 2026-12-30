import LeanNPHardness.CNFCertificate
import LeanNPHardness.CNFNormalization

/-!
# Canonical input length for one clause with at most two occurrences per name

At fixed width, the positive clause with names `0, 0, 1, 1, …` attains the
minimum. The multiplicity condition counts both signs together.
-/

namespace LeanNPHardness.CNF

open BinaryNatLists

namespace Clause

/-- The first `n` literals of the positive sequence with each name listed twice. -/
def positivePairedRange (n : ℕ) : Clause ℕ :=
  (List.range n).map fun i => .positive (i / 2)

@[simp] theorem length_positivePairedRange (n : ℕ) : (positivePairedRange n).length = n := by
  simp [positivePairedRange]

/-- Each name can appear only at its two consecutive positions. -/
theorem count_vars_positivePairedRange_le_two (n x : ℕ) :
    (positivePairedRange n).vars.count x ≤ 2 := by
  let positions := (List.range n).filter fun i => i / 2 == x
  have sub : positions ⊆ [2 * x, 2 * x + 1] := by
    intro i hi
    have eq : i / 2 = x := beq_iff_eq.mp (List.mem_filter.mp hi).2
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have len := ((List.nodup_range.filter _).subperm sub).length_le
  simp only [vars, positivePairedRange, List.map_map, Function.comp_def, Literal.var]
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  exact len

end Clause

namespace Formula

/-- The outer single-clause header, the width header, and all packed frames. -/
theorem encode_positivePairedRange_length (n : ℕ) :
    (Formula.encode [Clause.positivePairedRange n]).length =
      3 + natWireSize n + ((List.range n).map fun i => natWireSize (2 * (i / 2))).sum := by
  simp [encode_length, encodedSize_eq, Clause.encodedSize, Clause.positivePairedRange,
    List.map_map, Function.comp_def, Literal.toNat, show natWireSize 1 = 3 from rfl,
    Nat.add_assoc]

/-- Each packed literal fits in a frame as short as the width header. -/
theorem encode_positivePairedRange_length_le (n : ℕ) :
    (Formula.encode [Clause.positivePairedRange n]).length ≤ 3 + (n + 1) * natWireSize n := by
  have frames := List.sum_le_sum (l := List.range n)
    (f := fun i => natWireSize (2 * (i / 2))) (g := fun _ => natWireSize n)
    (fun i hi => natWireSize_mono (by have := List.mem_range.mp hi; omega))
  simp only [List.map_const', List.sum_const_nat, List.length_range] at frames
  rw [encode_positivePairedRange_length, Nat.add_mul, Nat.one_mul]
  omega

/-- Extending the clause adds the next packed literal and the increase in
the binary frame for the width. The outer singleton header is unchanged. -/
theorem encode_positivePairedRange_succ_length (n : ℕ) :
    (Formula.encode [Clause.positivePairedRange (n + 1)]).length =
      (Formula.encode [Clause.positivePairedRange n]).length + natWireSize (2 * (n / 2)) +
        (natWireSize (n + 1) - natWireSize n) := by
  rw [encode_positivePairedRange_length, encode_positivePairedRange_length, List.range_succ,
    List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have header : natWireSize n ≤ natWireSize (n + 1) := natWireSize_mono (Nat.le_succ n)
  omega

/-- One new literal costs at most the old width frame, and a new width digit
costs at most two further bits (one prefix bit and one payload bit). -/
theorem encode_positivePairedRange_succ_length_le (n : ℕ) :
    (Formula.encode [Clause.positivePairedRange (n + 1)]).length ≤
      (Formula.encode [Clause.positivePairedRange n]).length + natWireSize n + 2 := by
  rw [encode_positivePairedRange_succ_length]
  have literal := natWireSize_mono (show 2 * (n / 2) ≤ n by omega)
  have header := natWireSize_le_add_of_lt_shift (b := n) (k := 1)
    (show n + 1 < (n + 1) * 2 ^ 1 by omega)
  omega

/-- If width `n + 1` exceeds the budget `B ≥ 4`, then `B < (n+1) · natWireSize B`. -/
theorem positivePairedRange_budget_lt_mul_natWireSize (n budget : ℕ) (fits : 4 ≤ budget)
    (over : budget < (Formula.encode [Clause.positivePairedRange (n + 1)]).length) :
    budget < (n + 1) * natWireSize budget := by
  have minimum : 7 ≤ natWireSize budget := natWireSize_mono fits
  by_cases zero : n = 0
  · subst n
    change budget < 7 at over
    simpa using over.trans_le minimum
  by_cases small : budget < n * 4
  · exact small.trans_le (Nat.mul_le_mul (Nat.le_succ n) (by omega))
  -- Two more binary digits give four extra bits per frame.
  have shift : n <<< 2 ≤ budget := by rw [Nat.shiftLeft_eq]; omega
  have frame : natWireSize n + 4 ≤ natWireSize budget := by
    have digits := Nat.size_le_size shift
    rw [Nat.size_shiftLeft zero] at digits
    simp only [natWireSize, encodeNat_length_eq_size]
    omega
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (n + 1) frame)
  rw [Nat.mul_add]
  -- The extra 4(n+1) bits cover the outer header, new literal and header growth.
  have input := encode_positivePairedRange_length_le n
  have step := encode_positivePairedRange_succ_length_le n
  have width := natWireSize_le_two_mul_add_one n
  omega

/-- Choose a fitting width at least as large as the prescribed minimum.
Its successor exceeds the budget, and the chosen input uses more than half. -/
theorem exists_positivePairedRange_bracketing_budget (minWidth budget : ℕ)
    (fits : (Formula.encode [Clause.positivePairedRange minWidth]).length ≤ budget) :
    ∃ n ≥ minWidth, let N := (Formula.encode [Clause.positivePairedRange n]).length
      N ≤ budget ∧ budget < 2 * N ∧
        budget < (Formula.encode [Clause.positivePairedRange (n + 1)]).length := by
  let bits := fun n => (Formula.encode [Clause.positivePairedRange n]).length
  have width_le (w : ℕ) : w ≤ bits w := by
    simpa [bits, encode_length, vars, Clause.vars] using
      (vars_length_le_encodedSize [Clause.positivePairedRange w])
  let n := Nat.findGreatest (fun w => bits w ≤ budget) budget
  have greatest (w : ℕ) (hw : bits w ≤ budget) : w ≤ n :=
    Nat.le_findGreatest (P := fun w => bits w ≤ budget) ((width_le w).trans hw) hw
  have within : bits n ≤ budget :=
    Nat.findGreatest_spec (P := fun w => bits w ≤ budget) ((width_le minWidth).trans fits) fits
  have over : budget < bits (n + 1) := by
    apply lt_of_not_ge
    intro h
    exact (Nat.not_succ_le_self n) (greatest (n + 1) h)
  refine ⟨n, greatest minWidth fits, within, ?_, over⟩
  have step : bits (n + 1) ≤ bits n + natWireSize n + 2 :=
    encode_positivePairedRange_succ_length_le n
  have header : 3 + natWireSize n ≤ bits n := by
    rw [show bits n = _ from encode_positivePairedRange_length n]
    exact Nat.le_add_right _ _
  change budget < 2 * bits n
  omega

/-- Once a prescribed width fits, some width at least that large fits and
uses strictly more than half the budget. -/
theorem exists_positivePairedRange_length_in_budget_of_width (minWidth budget : ℕ)
    (fits : (Formula.encode [Clause.positivePairedRange minWidth]).length ≤ budget) :
    ∃ n ≥ minWidth, let N := (Formula.encode [Clause.positivePairedRange n]).length
      N ≤ budget ∧ budget < 2 * N := by
  obtain ⟨n, large, within, half, _⟩ :=
    exists_positivePairedRange_bracketing_budget minWidth budget fits
  exact ⟨n, large, within, half⟩

/-- Four bits encode one empty clause. Every budget from four bits onward
admits a paired clause whose canonical binary input uses more than half of it. -/
theorem exists_positivePairedRange_length_in_budget (budget : ℕ) (fits : 4 ≤ budget) :
    ∃ n, let N := (Formula.encode [Clause.positivePairedRange n]).length
      N ≤ budget ∧ budget < 2 * N := by
  obtain ⟨n, _, h⟩ := exists_positivePairedRange_length_in_budget_of_width 0 budget fits
  exact ⟨n, h⟩

end Formula

namespace Clause

/-- In a sorted list with at most two copies of a name, the prefix through
position `i` fits into two copies of the range through that name. -/
private theorem half_index_le_name (xs : List ℕ) (hs : xs.SortedLE)
    (counts : ∀ x, xs.count x ≤ 2) (i : ℕ) (hi : i < xs.length) : i / 2 ≤ xs[i] := by
  let names := List.range (xs[i] + 1)
  have capacity : (xs.take (i + 1)).Subperm (names ++ names) := by
    apply List.subperm_ext_iff.mpr
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hx
    have hji : j ≤ i := by omega
    have le := hs.getElem_le_getElem_of_le (hi := by omega) (hj := hi) hji
    have bound := ((List.take_sublist (i + 1) xs).count_le (a := xs[j])).trans (counts xs[j])
    simpa only [names, List.count_append, List.count_range, ite_eq_left (Nat.lt_succ_of_le le)]
      using bound
  have size := capacity.length_le
  simp only [names, List.length_take, List.length_append, List.length_range] at size
  omega

/-- The paired reference frames give a lower bound for the literal payload
before the formula and clause headers are added. -/
theorem pairedFrameSum_le_of_count_le_two (c : Clause ℕ) (counts : ∀ x, c.vars.count x ≤ 2) :
    ((List.range c.length).map fun i => natWireSize (2 * (i / 2))).sum ≤
      (c.map fun l => natWireSize l.toNat).sum := by
  let w := fun x => natWireSize (2 * x)
  let xs := c.vars.mergeSort (· ≤ ·)
  have perm : xs.Perm c.vars := List.mergeSort_perm _ _
  have len : xs.length = c.length := by simpa [Clause.vars] using perm.length_eq
  have bound : ((List.range c.length).map fun i => w (i / 2)).sum ≤ (xs.map w).sum := by
    apply List.Forall₂.sum_le_sum
    apply List.forall₂_of_length_eq_of_get (by simp [len])
    intro i h₁ h₂
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    apply natWireSize_mono
    apply Nat.mul_le_mul_left
    exact half_index_le_name xs List.sortedLE_mergeSort
      (fun x => (List.perm_iff_count.mp perm x) ▸ counts x) i (by simpa using h₂)
  rw [(perm.map w).sum_nat] at bound
  have signs := List.sum_le_sum (l := c) (f := fun l => w l.var)
    (g := fun l => natWireSize l.toNat) (fun l _ => by
      apply natWireSize_mono
      cases l <;> simp [Literal.var, Literal.toNat])
  simp only [Clause.vars, List.map_map, Function.comp_def] at bound
  exact bound.trans signs

end Clause

namespace Formula

/-- The paired positive clause minimizes canonical input length among single
clauses of the same width with at most two occurrences of each variable. -/
theorem encode_positivePairedRange_length_le_singleton (c : Clause ℕ)
    (counts : ∀ x, c.vars.count x ≤ 2) :
    (Formula.encode [Clause.positivePairedRange c.length]).length ≤
      (Formula.encode [c]).length := by
  have payload := c.pairedFrameSum_le_of_count_le_two counts
  rw [encode_positivePairedRange_length, encode_length, encodedSize_eq]
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Clause.encodedSize, show natWireSize 1 = 3 from rfl]
  omega

end Formula
end LeanNPHardness.CNF
