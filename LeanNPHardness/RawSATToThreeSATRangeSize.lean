import LeanNPHardness.RawSATToThreeSATSize

/-!
# Framing a single clause and bounding the output on a positive range

For every singleton the non-link framing depends only on the width.
For a clause of consecutive positive variables, at position `i`, the source frame encodes `2*i`. Each of the three literals
in the corresponding chain row costs at most a constant number of extra
bits over this source frame. The last three rows refer to the clause width,
whose frame is already present in the source.
-/

namespace LeanNPHardness
open CNF BinaryNatLists

namespace CNF.Formula

/-- One clause listing the positive variables from zero up to (and excluding) `n`. -/
def positiveRange (n : ℕ) : Formula ℕ := [(List.range n).map Literal.positive]

theorem variableDictionary_positiveRange (n : ℕ) :
    (positiveRange n).variableDictionary = List.range n := by
  simp [positiveRange, variableDictionary, vars, Clause.vars, Function.comp_def, Literal.var,
    (List.nodup_range).dedup]

theorem denseRename_positiveRange (n : ℕ) : (positiveRange n).denseRename = positiveRange n := by
  simp only [denseRename, rename, positiveRange, List.map_cons, List.map_nil, List.map_map,
    List.cons.injEq, and_true]
  apply List.map_congr_left
  intro i hi
  change Literal.positive ((positiveRange n).denseIndex i) = Literal.positive i
  rw [denseIndex, variableDictionary_positiveRange]
  have lookup := (List.nodup_range (n := n)).idxOf_getElem i (by simpa using List.mem_range.mp hi)
  rw [List.getElem_range] at lookup
  exact congrArg Literal.positive lookup

theorem encode_positiveRange_length (n : ℕ) :
    (positiveRange n).encode.length =
      3 + natWireSize n + ((List.range n).map fun i => natWireSize (2 * i)).sum := by
  simp [encode_length, encodedSize_eq, positiveRange, Clause.encodedSize, List.map_map,
    Function.comp_def, Literal.toNat, show natWireSize 1 = 3 from rfl, Nat.add_assoc]

end CNF.Formula

private theorem triple_encodedSize (a b c : Literal ℕ) :
    Clause.encodedSize [a, b, c] =
      5 + natWireSize a.toNat + natWireSize b.toNat + natWireSize c.toNat := by
  simp [Clause.encodedSize, show natWireSize 3 = 5 from rfl, Nat.add_assoc]

namespace CNF.Chain

/-- The outer count and five non-link rows for one clause of width `n`.
The first two rows cost 42 bits. The last three contribute 15 header bits
and nine literal frames at the final fresh indices. -/
def singletonFramingSize (n : ℕ) : ℕ :=
  natWireSize (n + 5) + 57 + 3 * natWireSize (4 * n + 6) +
    3 * natWireSize (4 * n + 11) + 2 * natWireSize (4 * n + 10) + natWireSize (4 * n + 15)

/-- All dependence on the source literals lies in the link rows. -/
theorem encode_chainThree_singleton_length (c : Clause ℕ) :
    (chainThree [c]).encode.length =
      singletonFramingSize c.length + ((chain 3 c).map Clause.encodedSize).sum := by
  have count : (chainThree [c]).length = c.length + 5 := by
    simp [chainThree_length, Formula.vars, Clause.vars]
  rw [Formula.encode_length, Formula.encodedSize_eq, count]
  simp only [singletonFramingSize, chainThree, out, block, tail, List.map_cons, List.map_nil,
    List.map_append, List.sum_append_nat, List.sum_cons, List.sum_nil, Nat.add_zero,
    triple_encodedSize, Literal.toNat, Nat.reduceAdd, Nat.reduceMul,
    show natWireSize 3 = 5 from rfl, show natWireSize 2 = 5 from rfl,
    show natWireSize 7 = 7 from rfl]
  ring_nf

/-- Charge the outer count and the nine width-dependent frames to the original
clause-width header. This bound applies at width zero as well. -/
theorem singletonFramingSize_le (n : ℕ) :
    singletonFramingSize n ≤ 10 * natWireSize n + 135 := by
  have header := natWireSize_le_add_of_lt_shift (b := n) (k := 3) (x := n + 5) (by omega)
  have frame (x : ℕ) (hx : x ≤ 4 * n + 15) : natWireSize x ≤ natWireSize n + 8 :=
    natWireSize_le_add_of_lt_shift (k := 4) (by omega)
  have lastPos := frame (4 * n + 6) (by omega)
  have tailNeg := frame (4 * n + 11) (by omega)
  have tailPos := frame (4 * n + 10) (by omega)
  have tailNext := frame (4 * n + 15) (by omega)
  unfold singletonFramingSize
  omega

/-- Compare the three output frames of each link to the literal at its
position in an increasing range. This also applies to a suffix starting at `i`. -/
theorem positiveRange_chain_size_le (i n : ℕ) :
    ((chain (2 * i + 3) ((List.range' i n).map Literal.positive)).map Clause.encodedSize).sum ≤
      3 * ((List.range' i n).map fun j => natWireSize (2 * j)).sum + 21 * n := by
  induction n generalizing i with
  | zero => simp [chain]
  | succ n ih =>
    have source := natWireSize_le_add_of_lt_shift (b := 2 * i) (k := 1)
      (x := 2 * (2 * i)) (by omega)
    have next := natWireSize_le_add_of_lt_shift (b := 2 * i) (k := 4)
      (x := 2 * (2 * i + 3 + 2) + 1) (by omega)
    have previous := natWireSize_le_add_of_lt_shift (b := 2 * i) (k := 3)
      (x := 2 * (2 * i + 3)) (by omega)
    have rest := ih (i + 1)
    rw [show 2 * (i + 1) + 3 = 2 * i + 3 + 2 by omega] at rest
    simp only [List.range'_succ, List.map_cons, chain, List.sum_cons, triple_encodedSize,
      Literal.double, Literal.toNat]
    omega

end CNF.Chain

namespace MachineAdapters.RawCNF

theorem accepts_positiveRange (n : ℕ) : rawSAT.accepts (Formula.positiveRange (n + 1)).encode := by
  refine ⟨_, rfl, fun _ => true, ?_⟩
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  exact ⟨.positive 0, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩, rfl⟩

/-- The three copy-sized frames per source literal are the leading term.
The remaining costs count the link overhead and the closing rows. -/
theorem toExactThree_positiveRange_length_overhead (n : ℕ) :
    let word := (Formula.positiveRange n).encode
    (toExactThree word).length ≤ 3 * word.length + 21 * n + 7 * natWireSize n + 126 := by
  have links := Chain.positiveRange_chain_size_le 0 n
  rw [← List.range_eq_range'] at links
  simp only [Nat.mul_zero, Nat.zero_add] at links
  have framing := Chain.singletonFramingSize_le n
  dsimp only
  rw [Formula.encode_positiveRange_length, toExactThree_encode, Formula.denseRename_positiveRange,
    Formula.positiveRange, Chain.encode_chainThree_singleton_length]
  simp only [List.length_map, List.length_range]
  omega

/-- The factor of 25 on nonempty range clauses also covers the two extra bits
that a negative first literal can require after positional renaming. -/
theorem toExactThree_positiveRange_length_add_two_le (n : ℕ) :
    let word := (Formula.positiveRange (n + 1)).encode
    (toExactThree word).length + 2 ≤ 25 * word.length := by
  cases n with
  | zero =>
    dsimp only
    rw [toExactThree_encode, Formula.encode_length, Formula.encode_length, Formula.encodedSize_eq,
      Formula.encodedSize_eq]
    decide
  | succ n =>
    have bound := toExactThree_positiveRange_length_overhead (n + 2)
    have length := Formula.encode_positiveRange_length (n + 2)
    have payload := List.sum_le_sum (l := List.range (n + 2)) (f := fun _ => 1)
      (g := fun i => natWireSize (2 * i)) (fun i _ => natWireSize_pos (2 * i))
    simp only [List.map_const', List.sum_const_nat, List.length_range, Nat.mul_one] at payload
    have header := natWireSize_mono (show 2 ≤ n + 2 by omega)
    change 5 ≤ natWireSize (n + 2) at header
    dsimp only at bound
    change (toExactThree (Formula.positiveRange (n + 2)).encode).length + 2 ≤
      25 * (Formula.positiveRange (n + 2)).encode.length
    omega

/-- On nonempty range clauses, every output uses at most 25 bits per input bit. -/
theorem toExactThree_positiveRange_length_le (n : ℕ) :
    let word := (Formula.positiveRange (n + 1)).encode
    (toExactThree word).length ≤ 25 * word.length :=
  (Nat.le_add_right _ 2).trans (toExactThree_positiveRange_length_add_two_le n)

/-- Including the empty clause, a uniform factor of 35 covers every width. -/
theorem toExactThree_positiveRange_length_le_all (n : ℕ) :
    let word := (Formula.positiveRange n).encode
    (toExactThree word).length ≤ 35 * word.length := by
  cases n with
  | zero =>
    dsimp only
    rw [toExactThree_encode, Formula.encode_length, Formula.encode_length, Formula.encodedSize_eq,
      Formula.encodedSize_eq]
    decide
  | succ n =>
    have := toExactThree_positiveRange_length_le n
    dsimp only at *
    omega

end MachineAdapters.RawCNF
end LeanNPHardness
