import LeanNPHardness.RawSATToThreeSATLowerBound

/-!
# Output growth on satisfiable raw SAT instances

A positive unit clause on variable zero costs four body bits. Its chain block
advances the fresh base by six and contains eleven fresh literal occurrences.
-/

namespace LeanNPHardness
open CNF BinaryNatLists

/-- Each positive unit row on variable zero has a three-bit count and one payload bit. -/
theorem CNF.Formula.encode_replicate_positiveUnit_length (n : ℕ) :
    (Formula.encode (List.replicate n [.positive 0])).length = 4 * n + (2 * n.size + 1) := by
  have unitSize : Clause.encodedSize [.positive 0] = 4 := rfl
  simp only [Formula.encode_length, Formula.encodedSize_eq, List.length_replicate,
    List.map_replicate, unitSize, List.sum_replicate_nat, natWireSize, encodeNat_length_eq_size]
  omega

namespace MachineAdapters.RawCNF

theorem accepts_replicate_positiveUnit (n : ℕ) :
    rawSAT.accepts (Formula.encode (List.replicate n [.positive 0])) := by
  refine ⟨_, rfl, fun _ => true, ?_⟩
  intro row hr
  obtain rfl := List.eq_of_mem_replicate hr
  exact ⟨.positive 0, by simp, rfl⟩

private theorem unitBlock_frames_le (v code : ℕ) (l : Literal ℕ) (h : code ≤ 2 * v) :
    11 * natWireSize code ≤ ((Chain.block v [l]).map Clause.encodedSize).sum := by
  have pos := natWireSize_mono h
  have neg := natWireSize_mono (show code ≤ 2 * v + 1 by omega)
  have posNext := natWireSize_mono (show code ≤ 2 * (v + 2) by omega)
  have negNext := natWireSize_mono (show code ≤ 2 * (v + 2) + 1 by omega)
  have posLast := natWireSize_mono (show code ≤ 2 * (v + 4) by omega)
  have negLast := natWireSize_mono (show code ≤ 2 * (v + 4) + 1 by omega)
  simp only [Chain.block, Chain.chain, List.cons_append, List.nil_append, Clause.encodedSize,
    List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Literal.toNat, Nat.reduceAdd, Nat.reduceMul, Nat.add_assoc]
  omega

/-- Charge just the eleven fresh literal frames per unit block after the split.
The bound is independent of which dictionary index the source literal receives. -/
theorem toExactThree_replicate_positiveUnit_length_ge (skip n : ℕ) :
    n * (11 * natWireSize (2 * (1 + 6 * skip))) ≤
      (toExactThree (Formula.encode (List.replicate (skip + n) [.positive 0]))).length := by
  rw [toExactThree_encode, Formula.encode_length, Formula.encodedSize_eq]
  simp only [Formula.denseRename, Formula.rename, List.map_replicate, List.map_cons, List.map_nil]
  apply Nat.le_trans ?_ (Nat.le_add_left _ _)
  apply Chain.replicate_suffix_bits_le
  intro w hw
  apply unitBlock_frames_le
  change 1 + 6 * skip ≤ w at hw
  omega

private theorem double_size_le (m : ℕ) (h : 3 ≤ m) : (m + m).size ≤ m := by
  apply Nat.size_le.mpr
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

/-- At both ends of a budget interval a single witness suffices: compare the
input with the lower endpoint and the required output with the upper one. -/
private theorem covers_budget (budget hi n : ℕ)
    (fits : (Formula.encode (List.replicate n [.positive 0])).length ≤ budget)
    (upper : budget ≤ hi)
    (large : hi * natWireSize hi ≤
      (toExactThree (Formula.encode (List.replicate n [.positive 0]))).length) :
    ∃ n : ℕ, let word := Formula.encode (List.replicate n [.positive 0])
      word.length ≤ budget ∧ budget * (2 * budget.size + 1) ≤ (toExactThree word).length := by
  refine ⟨n, fits, ?_⟩
  simpa only [natWireSize, encodeNat_length_eq_size] using
    (Nat.mul_le_mul upper (natWireSize_mono upper)).trans large

/-- The same bit-budget output lower bound holds on positive unit clauses alone. -/
theorem exists_replicate_positiveUnit_toExactThree_length_ge (budget : ℕ) (h : 13 ≤ budget) :
    ∃ n : ℕ, let word := Formula.encode (List.replicate n [.positive 0])
      word.length ≤ budget ∧ budget * (2 * budget.size + 1) ≤ (toExactThree word).length := by
  -- Three fixed inputs bridge the short budgets before the uniform split applies.
  by_cases h₂ : budget ≤ 26
  · apply covers_budget budget 26 2 h h₂
    rw [toExactThree_encode, Formula.encode_length, Formula.encodedSize_eq]
    decide
  by_cases h₅ : budget ≤ 48
  · apply covers_budget budget 48 5 (by change 27 ≤ budget; omega) h₅
    rw [toExactThree_encode, Formula.encode_length, Formula.encodedSize_eq]
    decide
  by_cases h₁₀ : budget ≤ 100
  · apply covers_budget budget 100 10 (by change 49 ≤ budget; omega) h₁₀
    rw [toExactThree_encode, Formula.encode_length, Formula.encodedSize_eq]
    decide
  let m := (budget - 1) / 10
  have hm : 10 ≤ m := by dsimp only [m]; omega
  refine ⟨m + m, ?_, ?_⟩
  · rw [Formula.encode_replicate_positiveUnit_length]
    have digits := double_size_le m (by omega)
    dsimp only [m] at *
    omega
  · have count : budget ≤ m * 11 := by dsimp only [m] at *; omega
    have code : budget ≤ 2 * (1 + 6 * m) := by dsimp only [m] at *; omega
    calc
      budget * (2 * budget.size + 1) = budget * natWireSize budget := by
        rw [natWireSize, encodeNat_length_eq_size]
      _ ≤ (m * 11) * natWireSize (2 * (1 + 6 * m)) :=
        Nat.mul_le_mul count (natWireSize_mono code)
      _ = m * (11 * natWireSize (2 * (1 + 6 * m))) := Nat.mul_assoc _ _ _
      _ ≤ _ := toExactThree_replicate_positiveUnit_length_ge m m

end MachineAdapters.RawCNF
end LeanNPHardness
