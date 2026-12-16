import LeanNPHardness.MachineRuntimeBounds
import LeanNPHardness.RawSATToThreeSATClauseLowerBound
import LeanNPHardness.RawSATToThreeSATUnitLowerBound

/-!
# Step lower bound for computing the raw exact-three word map

One TM2 step can make several pushes. Charging the increase in output length
at the machine's fixed push bound gives a lower bound on actual halting steps.
-/

namespace LeanNPHardness.MachineAdapters.RawCNF

open CNF MachinePrimitives MachineRuntime

private theorem steps_ge_of_output_bits (budget : ℕ) (word : List Bool) (fits : word.length ≤ budget)
    (emitted : budget * (2 * budget.size + 1) ≤ (toExactThree word).length)
    (computer : TM2Computable RawBoolList.finEncoding RawBoolList.finEncoding toExactThree) :
    2 * budget * budget.size ≤ (computer.outputsFun word).steps * machinePushBound computer.tm := by
  have growth : (toExactThree word).length ≤
      word.length + (computer.outputsFun word).steps * machinePushBound computer.tm := by
    simpa only [RawBoolList.encode_eq, List.length_map] using
      outputs_output_length_le (computer.outputsFun word)
  have bound := emitted.trans (growth.trans (Nat.add_le_add_right fits _))
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm budget 2,
    Nat.add_comm budget] at bound
  exact Nat.le_of_add_le_add_right bound

/-- For every bit budget of at least thirteen, the same canonical word forces
this much stack growth on every finite machine computing the exact word map. -/
theorem exists_replicate_empty_toExactThree_steps_ge (budget : ℕ) (h : 13 ≤ budget) :
    ∃ n : ℕ,
      let word := Formula.encode (List.replicate n [])
      word.length ≤ budget ∧ ∀ computer : TM2Computable RawBoolList.finEncoding
          RawBoolList.finEncoding toExactThree,
        2 * budget * budget.size ≤
          (computer.outputsFun word).steps * machinePushBound computer.tm := by
  obtain ⟨n, fits, emitted⟩ := exists_replicate_empty_toExactThree_length_ge budget h
  exact ⟨n, fits, steps_ge_of_output_bits budget _ fits emitted⟩

/-- For each budget the same satisfiable word forces the bound on every machine
computing this exact reduction. The step count is the actual halting time. -/
theorem exists_replicate_positiveUnit_toExactThree_steps_ge (budget : ℕ) (h : 13 ≤ budget) :
    ∃ n : ℕ,
      let word := Formula.encode (List.replicate n [.positive 0])
      rawSAT.accepts word ∧ word.length ≤ budget ∧
        ∀ computer : TM2Computable RawBoolList.finEncoding RawBoolList.finEncoding toExactThree,
          2 * budget * budget.size ≤
            (computer.outputsFun word).steps * machinePushBound computer.tm := by
  obtain ⟨n, fits, emitted⟩ := exists_replicate_positiveUnit_toExactThree_length_ge budget h
  exact ⟨n, accepts_replicate_positiveUnit n, fits, steps_ge_of_output_bits budget _ fits emitted⟩

private theorem exists_steps_gt_affine (family : ℕ → List Bool)
    (computer : TM2Computable RawBoolList.finEncoding RawBoolList.finEncoding toExactThree)
    (costly : ∀ budget, 13 ≤ budget → ∃ n, (family n).length ≤ budget ∧
      2 * budget * budget.size ≤ (computer.outputsFun (family n)).steps * machinePushBound computer.tm)
    (slope intercept : ℕ) :
    ∃ n, slope * (family n).length + intercept < (computer.outputsFun (family n)).steps := by
  let pushes := machinePushBound computer.tm
  let exponent := 13 + (slope + intercept) * pushes
  let budget := 2 ^ exponent
  have large : 13 ≤ budget :=
    (show 13 ≤ exponent by simp [exponent]).trans Nat.lt_two_pow_self.le
  obtain ⟨n, fits, cost⟩ := costly budget large
  refine ⟨n, ?_⟩
  have allowance : slope * (family n).length + intercept ≤
      (slope + intercept) * budget := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left slope fits)
      (Nat.le_mul_of_pos_right intercept (by omega))
  have digits : (slope + intercept) * pushes < budget.size := by
    rw [show budget = 2 ^ exponent from rfl, Nat.size_pow]
    dsimp only [exponent]
    omega
  have tooSmall : ((slope + intercept) * budget) * pushes < 2 * budget * budget.size := calc
    _ = budget * ((slope + intercept) * pushes) := by ac_rfl
    _ < budget * budget.size := Nat.mul_lt_mul_of_pos_left digits (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  exact Nat.lt_of_mul_lt_mul_right
    (((Nat.mul_le_mul_right pushes allowance).trans_lt tooSmall).trans_le cost)

/-- Every affine step bound in the original word length fails on a canonical
input, even when the slope and intercept are chosen for this particular machine. -/
theorem exists_replicate_empty_toExactThree_steps_gt_affine
    (computer : TM2Computable RawBoolList.finEncoding RawBoolList.finEncoding toExactThree)
    (slope intercept : ℕ) :
    ∃ n : ℕ,
      let word := Formula.encode (List.replicate n [])
      slope * word.length + intercept < (computer.outputsFun word).steps := by
  apply exists_steps_gt_affine _ computer _ slope intercept
  intro budget h
  obtain ⟨n, fits, cost⟩ := exists_replicate_empty_toExactThree_steps_ge budget h
  exact ⟨n, fits, cost computer⟩

/-- Every affine step bound already fails on a satisfiable canonical input. -/
theorem exists_replicate_positiveUnit_toExactThree_steps_gt_affine
    (computer : TM2Computable RawBoolList.finEncoding RawBoolList.finEncoding toExactThree)
    (slope intercept : ℕ) :
    ∃ n : ℕ,
      let word := Formula.encode (List.replicate n [.positive 0])
      rawSAT.accepts word ∧ slope * word.length + intercept < (computer.outputsFun word).steps := by
  let family (n : ℕ) := Formula.encode (List.replicate n [.positive 0])
  obtain ⟨n, slow⟩ := exists_steps_gt_affine family computer (fun budget h => by
    obtain ⟨n, _, fits, cost⟩ := exists_replicate_positiveUnit_toExactThree_steps_ge budget h
    exact ⟨n, fits, cost computer⟩) slope intercept
  exact ⟨n, accepts_replicate_positiveUnit n, slow⟩

/-- One satisfiable clause on one variable forces the same actual-step bound. -/
theorem exists_singleton_replicate_positive_toExactThree_steps_ge (budget : ℕ) (h : 7 ≤ budget) :
    ∃ n : ℕ,
      let word := Formula.encode [List.replicate (n + 1) (.positive 0)]
      rawSAT.accepts word ∧ word.length ≤ budget ∧
        ∀ computer : TM2Computable RawBoolList.finEncoding RawBoolList.finEncoding toExactThree,
          2 * budget * budget.size ≤
            (computer.outputsFun word).steps * machinePushBound computer.tm := by
  obtain ⟨n, fits, emitted⟩ := exists_singleton_replicate_positive_toExactThree_length_ge budget h
  exact ⟨n, accepts_singleton_replicate_positive n, fits, steps_ge_of_output_bits budget _ fits emitted⟩

/-- Every affine actual-step bound fails already on the one-clause yes-instances. -/
theorem exists_singleton_replicate_positive_toExactThree_steps_gt_affine
    (computer : TM2Computable RawBoolList.finEncoding RawBoolList.finEncoding toExactThree)
    (slope intercept : ℕ) :
    ∃ n : ℕ,
      let word := Formula.encode [List.replicate (n + 1) (.positive 0)]
      rawSAT.accepts word ∧ slope * word.length + intercept < (computer.outputsFun word).steps := by
  let family (n : ℕ) := Formula.encode [List.replicate (n + 1) (.positive 0)]
  obtain ⟨n, slow⟩ := exists_steps_gt_affine family computer (fun budget h => by
    obtain ⟨n, _, fits, cost⟩ := exists_singleton_replicate_positive_toExactThree_steps_ge budget (by omega)
    exact ⟨n, fits, cost computer⟩) slope intercept
  exact ⟨n, accepts_singleton_replicate_positive n, slow⟩

end LeanNPHardness.MachineAdapters.RawCNF
