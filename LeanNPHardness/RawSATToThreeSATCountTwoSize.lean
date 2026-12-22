import LeanNPHardness.CNFChainDenseFrames
import LeanNPHardness.RawSATToThreeSATDistinctSize

/-!
# Complete binary output size with at most two occurrences per name

The singleton input may contain either polarity and may repeat a name.
Its width header pays for the framing outside the links.
-/

namespace LeanNPHardness.MachineAdapters.RawCNF

open CNF BinaryNatLists

/-- The link rows cost at most three copies of the original literal payload
plus 27 bits per occurrence. The remaining framing depends only on the width. -/
theorem toExactThree_length_le_of_count_le_two (c : Clause ℕ) (counts : ∀ x, c.vars.count x ≤ 2) :
    (toExactThree (Formula.encode [c])).length ≤
      3 * (c.map fun l => natWireSize l.toNat).sum + 27 * c.length +
        Chain.singletonFramingSize c.length := by
  have rows := Chain.chain_rename_encodedSize_le_of_count_le_two c (Formula.denseIndex [c]) counts
  have dense := Chain.doubledDenseFrameSum_le_of_count_le_two c counts
  rw [toExactThree_encode]
  change (Chain.chainThree [c.map (Literal.rename (Formula.denseIndex [c]))]).encode.length ≤ _
  rw [Chain.encode_chainThree_singleton_length, List.length_map]
  omega

/-- Every literal frame costs at least three bits except positive zero, whose
one-bit frame can be charged two extra bits to an occurrence of name zero. -/
private theorem payload_with_zero_count (c : Clause ℕ) :
    3 * c.length ≤ (c.map fun l => natWireSize l.toNat).sum + 2 * c.vars.count 0 := by
  induction c with
  | nil => simp [Clause.vars]
  | cons l ls ih =>
    have cost : 3 ≤ natWireSize l.toNat + 2 * (if l.var = 0 then 1 else 0) := by
      by_cases h : l.var = 0
      · have := natWireSize_pos l.toNat
        rw [ite_eq_left h]
        omega
      · have code := l.var_le_toNat
        have lower := natWireSize_mono (show 1 ≤ l.toNat by omega)
        change 3 ≤ natWireSize l.toNat at lower
        simpa [h] using lower
    simp only [Clause.vars, List.map_cons, List.count_cons, beq_iff_eq, List.sum_cons,
      List.length_cons] at ih ⊢
    omega

/-- For every nonempty clause with at most two occurrences of any name, the
raw output uses at most 25 bits per original binary input bit. -/
theorem toExactThree_count_le_two_length_le (c : Clause ℕ) (counts : ∀ x, c.vars.count x ≤ 2)
    (nonempty : c ≠ []) :
    (toExactThree (Formula.encode [c])).length ≤ 25 * (Formula.encode [c]).length := by
  by_cases short : c.length < 2
  · have distinct : c.vars.Nodup := by
      cases c with
      | nil => simp [Clause.vars]
      | cons l ls =>
        simp only [List.length_cons] at short
        have : ls.length = 0 := by omega
        simp [List.length_eq_zero_iff.mp this, Clause.vars]
    exact toExactThree_distinct_length_le c distinct nonempty
  have output := toExactThree_length_le_of_count_le_two c counts
  have framing := Chain.singletonFramingSize_le c.length
  have payload := payload_with_zero_count c
  have zeroes := counts 0
  have header := natWireSize_mono (show 2 ≤ c.length by omega)
  change 5 ≤ natWireSize c.length at header
  rw [Formula.encode_length, Formula.encodedSize_eq]
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Clause.encodedSize, show natWireSize 1 = 3 from rfl]
  omega

/-- Including the empty clause, the whole raw output uses at most 35 bits
per input bit. -/
theorem toExactThree_count_le_two_length_le_all (c : Clause ℕ) (counts : ∀ x, c.vars.count x ≤ 2) :
    (toExactThree (Formula.encode [c])).length ≤ 35 * (Formula.encode [c]).length := by
  by_cases empty : c = []
  · subst c
    exact toExactThree_distinct_length_le_all [] (by simp [Clause.vars])
  · have := toExactThree_count_le_two_length_le c counts empty
    omega

end LeanNPHardness.MachineAdapters.RawCNF
