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

namespace MachineAdapters.RawCNF

private def emptyBodyBits (v n : ℕ) : ℕ :=
  ((Chain.out v (List.replicate n [])).map Clause.encodedSize).sum

private theorem emptyBodyBits_succ (v n : ℕ) :
    emptyBodyBits v (n + 1) =
      ((Chain.block v []).map Clause.encodedSize).sum + emptyBodyBits (v + 4) n := by
  rw [emptyBodyBits, List.replicate_succ, Chain.out, List.map_append, List.sum_append_nat]
  rfl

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

private theorem emptyBody_frames_le (v n code : ℕ) (h : code ≤ 2 * v) :
    n * (9 * natWireSize code) ≤ emptyBodyBits v n := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, emptyBodyBits_succ, Nat.add_comm (n * _)]
    exact Nat.add_le_add (emptyBlock_frames_le v code h) (ih (v + 4) (by omega))

private theorem emptyBody_skip_le (v skip n : ℕ) :
    emptyBodyBits (v + 4 * skip) n ≤ emptyBodyBits v (skip + n) := by
  induction skip generalizing v with
  | zero => simp
  | succ skip ih =>
    rw [Nat.succ_add, emptyBodyBits_succ,
      show v + 4 * (skip + 1) = (v + 4) + 4 * skip by omega]
    exact (ih (v + 4)).trans (Nat.le_add_left _ _)

/-- After skipping the first empty blocks, charge all nine literal frames
per remaining block at the smallest packed index in that suffix. -/
theorem toExactThree_replicate_empty_length_ge (skip n : ℕ) :
    n * (9 * natWireSize (2 * (1 + 4 * skip))) ≤
      (toExactThree (Formula.encode (List.replicate (skip + n) []))).length := by
  rw [toExactThree_encode, Formula.encode_length, Formula.encodedSize_eq]
  simp only [Formula.denseRename, Formula.rename, List.map_replicate, List.map_nil]
  exact ((emptyBody_frames_le (1 + 4 * skip) n _ (Nat.le_refl _)).trans
    (emptyBody_skip_le 1 skip n)).trans (Nat.le_add_left _ _)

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
