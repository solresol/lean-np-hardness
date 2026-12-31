import LeanNPHardness.MachineCompositionRuntime

/-!
# Actual steps of sequential composition

A canonical halt can occur at only one step count. This lets us count the
transfer even when a time bound or an alphabet conversion changes the witness.
-/

namespace LeanNPHardness

open Computability Turing

/-- Runs on the same input reaching a canonical halt have the same length.
After the halt, every further iteration returns `none`. -/
theorem MachineRuntime.outputs_steps_eq {tm : FinTM2}
    {input : List (tm.Γ tm.k₀)} {out₁ out₂ : List (tm.Γ tm.k₁)}
    (first : TM2Outputs tm input (some out₁))
    (second : TM2Outputs tm input (some out₂)) :
    first.steps = second.steps := by
  have le {x y : List (tm.Γ tm.k₁)} (r : TM2Outputs tm input (some x))
      (s : TM2Outputs tm input (some y)) : s.steps ≤ r.steps := by
    by_contra! lt
    have later := s.evals_in_steps
    rw [show s.steps = (s.steps - r.steps - 1 + 1) + r.steps by omega,
      Function.iterate_add_apply, r.evals_in_steps, Function.iterate_succ_apply] at later
    change (flip Option.bind tm.step)^[s.steps - r.steps - 1] none = some (haltList tm y) at later
    rw [Function.iterate_fixed (f := flip Option.bind tm.step) (x := none) rfl] at later
    contradiction
  exact Nat.le_antisymm (le second first) (le first second)

namespace MachineComposition

/-- Actual halting time adds both component runs and exactly four steps per
intermediate symbol plus four fixed steps, even for the empty word. -/
theorem compositionComputableInPolyTime_steps {α β γ : Type}
    {source : FinEncoding α} {middle : FinEncoding β} {target : FinEncoding γ}
    {f : α → β} {g : β → γ}
    (first : TM2ComputableInPolyTime source middle f)
    (second : TM2ComputableInPolyTime middle target g) (a : α) :
    ((compositionComputableInPolyTime source middle target f g first second).outputsFun a).steps =
      (second.outputsFun (f a)).steps +
        (4 * (middle.encode (f a)).length + 4 + (first.outputsFun a).steps) := by
  let symbols := (middle.encode (f a)).map first.outputAlphabet.invFun
  let right := second.outputsFun (f a)
  let run := compositionMachine_outputsInTime first.toTM2ComputableAux second.toTM2ComputableAux
    _ symbols ((target.encode (g (f a))).map second.outputAlphabet.invFun) _ _
    (first.outputsFun a)
    { steps := right.steps
      evals_in_steps := by
        unfold symbols
        rw [map_outputAlphabet_invFun_middleAlphabetEquiv]
        exact right.evals_in_steps
      steps_le_m := right.steps_le_m }
  let composed := compositionComputableInPolyTime source middle target f g first second
  refine (MachineRuntime.outputs_steps_eq (composed.outputsFun a).toTM2Outputs
    run.toTM2Outputs).trans ?_
  change right.steps + (4 * symbols.length + 4 + (first.outputsFun a).steps) = _
  simp only [symbols, List.length_map, right]

end MachineComposition

end LeanNPHardness
