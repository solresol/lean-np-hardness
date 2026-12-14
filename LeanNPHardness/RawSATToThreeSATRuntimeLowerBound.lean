import LeanNPHardness.MachineRuntimeBounds
import LeanNPHardness.RawSATToThreeSATLowerBound

/-!
# Step lower bound for computing the raw exact-three word map

One TM2 step can make several pushes. Charging the increase in output length
at the machine's fixed push bound gives a lower bound on actual halting steps.
-/

namespace LeanNPHardness.MachineAdapters.RawCNF

open CNF MachinePrimitives MachineRuntime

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
  let word := Formula.encode (List.replicate n [])
  refine ⟨n, fits, ?_⟩
  intro computer
  have growth : (toExactThree word).length ≤
      word.length + (computer.outputsFun word).steps * machinePushBound computer.tm := by
    simpa only [RawBoolList.encode_eq, List.length_map] using
      outputs_output_length_le (computer.outputsFun word)
  have bound := emitted.trans (growth.trans (Nat.add_le_add_right fits _))
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm budget 2,
    Nat.add_comm budget] at bound
  exact Nat.le_of_add_le_add_right bound

/-- Every affine step bound in the original word length fails on a canonical
input, even when the slope and intercept are chosen for this particular machine. -/
theorem exists_replicate_empty_toExactThree_steps_gt_affine
    (computer : TM2Computable RawBoolList.finEncoding RawBoolList.finEncoding toExactThree)
    (slope intercept : ℕ) :
    ∃ n : ℕ,
      let word := Formula.encode (List.replicate n [])
      slope * word.length + intercept < (computer.outputsFun word).steps := by
  let pushes := machinePushBound computer.tm
  let exponent := 13 + (slope + intercept) * pushes
  let budget := 2 ^ exponent
  have large : 13 ≤ budget :=
    (show 13 ≤ exponent by simp [exponent]).trans Nat.lt_two_pow_self.le
  obtain ⟨n, fits, cost⟩ := exists_replicate_empty_toExactThree_steps_ge budget large
  refine ⟨n, ?_⟩
  have allowance : slope * (Formula.encode (List.replicate n [])).length + intercept ≤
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
    (((Nat.mul_le_mul_right pushes allowance).trans_lt tooSmall).trans_le (cost computer))

end LeanNPHardness.MachineAdapters.RawCNF
