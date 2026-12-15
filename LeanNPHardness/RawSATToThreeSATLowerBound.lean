import LeanNPHardness.RawSATToThreeSATSize

/-!
# Worst-case binary output size of the raw exact-three reduction

Each empty source clause costs one body bit and advances the chain's fresh
variable by four. After a prefix of empty clauses, all nine packed literals
in each subsequent block have at least the bit width set by that prefix.
-/

namespace LeanNPHardness
open CNF BinaryNatLists

/-- Empty clauses cost one bit apiece in addition to the outer count frame. -/
theorem CNF.Formula.encode_replicate_empty_length (n : ℕ) :
    (Formula.encode (List.replicate n [])).length = n + (2 * n.size + 1) := by
  have empty : Clause.encodedSize [] = 1 := rfl
  simp only [Formula.encode_length, Formula.encodedSize_eq, List.length_replicate,
    List.map_replicate, empty, List.sum_replicate_nat, Nat.mul_one,
    natWireSize, encodeNat_length_eq_size, Nat.add_comm n]

namespace CNF.Chain

private def bodyBits (c : Clause ℕ) (v n : ℕ) : ℕ :=
  ((out v (List.replicate n c)).map Clause.encodedSize).sum

private theorem bodyBits_succ (c : Clause ℕ) (v n : ℕ) :
    bodyBits c v (n + 1) =
      ((block v c).map Clause.encodedSize).sum + bodyBits c (v + 2 * (c.length + 2)) n := by
  rw [bodyBits, List.replicate_succ, out, List.map_append, List.sum_append_nat]
  rfl

/-- Skip a prefix of repeated clauses, then charge a uniform bit cost to each
remaining block. The closing rows and the bits in the skipped prefix are free. -/
theorem replicate_suffix_bits_le (c : Clause ℕ) (v skip n cost : ℕ)
    (charge : ∀ w, v + 2 * (c.length + 2) * skip ≤ w →
      cost ≤ ((block w c).map Clause.encodedSize).sum) :
    n * cost ≤ ((out v (List.replicate (skip + n) c)).map Clause.encodedSize).sum := by
  change n * cost ≤ bodyBits c v (skip + n)
  induction skip generalizing v with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at *
    induction n generalizing v with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, bodyBits_succ, Nat.add_comm (n * cost)]
      exact Nat.add_le_add (charge v le_rfl) (ih _ (fun w hw => charge w (by omega)))
  | succ skip ih =>
    rw [Nat.succ_add, bodyBits_succ]
    apply Nat.le_trans ?_ (Nat.le_add_left _ _)
    apply ih
    intro w hw
    apply charge
    simpa only [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hw

end CNF.Chain

namespace MachineAdapters.RawCNF

private theorem emptyBlock_frames_le (v code : ℕ) (h : code ≤ 2 * v) :
    9 * natWireSize code ≤ ((Chain.block v []).map Clause.encodedSize).sum := by
  have pos := natWireSize_mono h
  have neg := natWireSize_mono (show code ≤ 2 * v + 1 by omega)
  have posNext := natWireSize_mono (show code ≤ 2 * (v + 2) by omega)
  have negNext := natWireSize_mono (show code ≤ 2 * (v + 2) + 1 by omega)
  simp only [Chain.block, Chain.chain, List.nil_append, Clause.encodedSize, List.length_nil,
    Nat.zero_add, Nat.mul_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Literal.toNat]
  omega

/-- After skipping the first empty blocks, charge all nine literal frames
per remaining block at the smallest packed index in that suffix. -/
theorem toExactThree_replicate_empty_length_ge (skip n : ℕ) :
    n * (9 * natWireSize (2 * (1 + 4 * skip))) ≤
      (toExactThree (Formula.encode (List.replicate (skip + n) []))).length := by
  rw [toExactThree_encode, Formula.encode_length, Formula.encodedSize_eq]
  simp only [Formula.denseRename, Formula.rename, List.map_replicate, List.map_nil]
  apply Nat.le_trans ?_ (Nat.le_add_left _ _)
  apply Chain.replicate_suffix_bits_le
  intro w hw
  apply emptyBlock_frames_le
  change 1 + 4 * skip ≤ w at hw
  omega

/-- For every bit budget of at least thirteen, some canonical input consisting
of empty clauses fits the budget and emits at least `budget * (2 * budget.size + 1)` bits. -/
theorem exists_replicate_empty_toExactThree_length_ge (budget : ℕ) (h : 13 ≤ budget) :
    ∃ n : ℕ,
      let word := Formula.encode (List.replicate n [])
      word.length ≤ budget ∧ budget * (2 * budget.size + 1) ≤ (toExactThree word).length := by
  let m := (budget - 1) / 6
  refine ⟨m + m, ?_, ?_⟩
  · rw [Formula.encode_replicate_empty_length]
    have digits : (m + m).size ≤ m + m := Nat.size_le.mpr Nat.lt_two_pow_self
    dsimp only [m] at *
    omega
  · have count : budget ≤ m * 9 := by dsimp only [m]; omega
    have code : budget ≤ 2 * (1 + 4 * m) := by dsimp only [m]; omega
    calc
      budget * (2 * budget.size + 1) = budget * natWireSize budget := by
        rw [natWireSize, encodeNat_length_eq_size]
      _ ≤ (m * 9) * natWireSize (2 * (1 + 4 * m)) :=
        Nat.mul_le_mul count (natWireSize_mono code)
      _ = m * (9 * natWireSize (2 * (1 + 4 * m))) := Nat.mul_assoc _ _ _
      _ ≤ _ := toExactThree_replicate_empty_length_ge m m

end MachineAdapters.RawCNF
end LeanNPHardness
