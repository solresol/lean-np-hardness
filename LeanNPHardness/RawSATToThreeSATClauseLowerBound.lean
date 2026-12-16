import LeanNPHardness.RawSATToThreeSATSize

/-!
# Binary output growth within a single source clause

Each literal in a chain emits two fresh literal frames. A prefix raises the
minimum fresh index for every remaining link, even if the entire source clause
repeats the same literal.
-/

namespace LeanNPHardness

open CNF BinaryNatLists

namespace CNF.Chain

/-- Each suffix link emits a positive and a negative fresh literal. Both packed
codes are at least the positive code at the start of the suffix. -/
theorem chain_suffix_frames_le (p code : ℕ) (front suffix : Clause ℕ)
    (hc : code ≤ 2 * (p + 2 * front.length)) :
    suffix.length * (2 * natWireSize code) ≤
      ((chain p (front ++ suffix)).map Clause.encodedSize).sum := by
  induction front generalizing p with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.nil_append] at *
    induction suffix generalizing p with
    | nil => simp
    | cons l ls ih =>
      have pos := natWireSize_mono hc
      have neg := natWireSize_mono (show code ≤ 2 * (p + 2) + 1 by omega)
      have row : 2 * natWireSize code ≤
          Clause.encodedSize [l.double, .negative (p + 2), .positive p] := by
        simp only [Clause.encodedSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Literal.toNat]
        omega
      rw [List.length_cons, Nat.succ_mul, chain, List.map_cons, List.sum_cons, Nat.add_comm _ (2 * _)]
      exact Nat.add_le_add row (ih (p + 2) (by omega))
  | cons l ls ih =>
    simp only [List.length_cons] at hc
    rw [List.cons_append, chain, List.map_cons, List.sum_cons]
    exact (ih (p + 2) (by omega)).trans (Nat.le_add_left _ _)

end CNF.Chain

/-- The singleton costs three outer-count bits, a clause count frame and one bit per literal. -/
theorem CNF.Formula.encode_singleton_replicate_positive_length (n : ℕ) :
    (Formula.encode [List.replicate n (.positive 0)]).length = n + 2 * n.size + 4 := by
  simp only [Formula.encode_length, Formula.encodedSize_eq, Clause.encodedSize,
    List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, List.length_replicate, List.map_replicate, List.sum_replicate_nat]
  rw [show natWireSize (0 + 1) = 3 from rfl,
    show natWireSize (Literal.toNat (.positive 0)) = 1 from rfl,
    Nat.mul_one, natWireSize, encodeNat_length_eq_size]
  omega

/-- Seven bits is the minimum input length for the nonempty repeated-literal family. -/
theorem CNF.Formula.seven_le_encode_singleton_replicate_positive_length (n : ℕ) :
    7 ≤ (Formula.encode [List.replicate (n + 1) (.positive 0)]).length := by
  rw [Formula.encode_singleton_replicate_positive_length]
  have digits : 0 < (n + 1).size := Nat.size_pos.mpr (by omega)
  omega

namespace MachineAdapters.RawCNF

theorem accepts_singleton_replicate_positive (n : ℕ) :
    rawSAT.accepts (Formula.encode [List.replicate (n + 1) (.positive 0)]) := by
  refine ⟨_, rfl, fun _ => true, ?_⟩
  intro row hr
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨.positive 0, by simp, rfl⟩

/-- The fresh frames in any suffix of a singleton clause give an output lower bound,
independently of the signs and names of the source literals. -/
theorem toExactThree_singleton_suffix_length_ge (front suffix : Clause ℕ) :
    suffix.length * (2 * natWireSize (2 * (3 + 2 * front.length))) ≤
      (toExactThree (Formula.encode [front ++ suffix])).length := by
  let rename := Literal.rename (Formula.denseIndex [front ++ suffix])
  have frames := Chain.chain_suffix_frames_le 3 (2 * (3 + 2 * front.length))
    (front.map rename) (suffix.map rename) (by simp)
  simp only [List.length_map] at frames
  rw [toExactThree_encode, Formula.encode_length, Formula.encodedSize_eq]
  simp only [Formula.denseRename, Formula.rename, List.map_cons, List.map_nil, List.map_append,
    Chain.chainThree, Chain.out, Chain.block, List.sum_cons, List.sum_append_nat, Nat.reduceAdd]
  dsimp only [rename] at frames
  omega

private theorem covers_budget (budget hi n : ℕ)
    (fits : (Formula.encode [List.replicate (n + 1) (.positive 0)]).length ≤ budget)
    (upper : budget ≤ hi)
    (large : hi * natWireSize hi ≤
      (toExactThree (Formula.encode [List.replicate (n + 1) (.positive 0)])).length) :
    ∃ n : ℕ, let word := Formula.encode [List.replicate (n + 1) (.positive 0)]
      word.length ≤ budget ∧ budget * (2 * budget.size + 1) ≤ (toExactThree word).length := by
  refine ⟨n, fits, ?_⟩
  simpa only [natWireSize, encodeNat_length_eq_size] using
    (Nat.mul_le_mul upper (natWireSize_mono upper)).trans large

private theorem six_mul_size_le (k : ℕ) : (6 * (k + 13)).size ≤ k + 7 := by
  apply Nat.size_le.mpr
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.succ_add, pow_succ]; omega

/-- For each budget, one nonempty clause consisting only of positive zero literals
already attains the output lower bound. -/
theorem exists_singleton_replicate_positive_toExactThree_length_ge (budget : ℕ) (h : 7 ≤ budget) :
    ∃ n : ℕ, let word := Formula.encode [List.replicate (n + 1) (.positive 0)]
      word.length ≤ budget ∧ budget * (2 * budget.size + 1) ≤ (toExactThree word).length := by
  by_cases h₁ : budget ≤ 10
  · apply covers_budget budget 10 0 h h₁
    rw [toExactThree_encode, Formula.encode_length, Formula.encodedSize_eq]
    decide
  by_cases h₃ : budget ≤ 21
  · apply covers_budget budget 21 2 (by change 11 ≤ budget; omega) h₃
    rw [toExactThree_encode, Formula.encode_length, Formula.encodedSize_eq]
    decide
  by_cases h₁₀ : budget ≤ 35
  · apply covers_budget budget 35 9 (by change 22 ≤ budget; omega) h₁₀
    rw [toExactThree_encode, Formula.encode_length, Formula.encodedSize_eq]
    decide
  by_cases h₂₂ : budget ≤ 63
  · apply covers_budget budget 63 21 (by change 36 ≤ budget; omega) h₂₂
    rw [toExactThree_encode, Formula.encode_length, Formula.encodedSize_eq]
    decide
  by_cases h₄₈ : budget ≤ 95
  · apply covers_budget budget 95 47 (by change 64 ≤ budget; omega) h₄₈
    rw [toExactThree_encode, Formula.encode_length, Formula.encodedSize_eq]
    decide
  -- Of the 6m literal occurrences, skip 2m and charge 4m links.
  -- This gives 8m frames, each with packed code at least 8m.
  let k := (budget - 96) / 8
  let m := k + 13
  have interval : 8 * k + 96 ≤ budget ∧ budget ≤ 8 * m := by dsimp only [k, m]; omega
  refine ⟨6 * m - 1, ?_⟩
  rw [Nat.sub_add_cancel (show 1 ≤ 6 * m by dsimp only [m]; omega)]
  constructor
  · rw [Formula.encode_singleton_replicate_positive_length]
    have digits := six_mul_size_le k
    dsimp only [m]
    omega
  · have frames := toExactThree_singleton_suffix_length_ge
        (List.replicate (2 * m) (.positive 0)) (List.replicate (4 * m) (.positive 0))
    rw [← List.replicate_add, show 2 * m + 4 * m = 6 * m by omega] at frames
    simp only [List.length_replicate] at frames
    calc
      budget * (2 * budget.size + 1) = budget * natWireSize budget := by
        rw [natWireSize, encodeNat_length_eq_size]
      _ ≤ (4 * m * 2) * natWireSize (2 * (3 + 2 * (2 * m))) :=
        Nat.mul_le_mul (by omega) (natWireSize_mono (by omega))
      _ = _ := Nat.mul_assoc _ _ _
      _ ≤ _ := frames

end MachineAdapters.RawCNF
end LeanNPHardness
