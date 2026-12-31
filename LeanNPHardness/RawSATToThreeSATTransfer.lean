import LeanNPHardness.MachineCompositionSteps
import LeanNPHardness.RawSATToThreeSAT
import LeanNPHardness.CNFPairedUnarySize

/-!
# Unary transfer in the sequential raw SAT to exact 3-SAT machine

The intermediate dense formula crosses a stack boundary even when the final
binary output is short. The step bounds here concern this implementation.
-/

namespace LeanNPHardness.MachineAdapters.RawCNF

open CNF MachineComposition

/-- The five component runs and four transfers, in the grouping of the
actual composition. The first transfer uses the normalized formula, including
the fallback on malformed input. -/
theorem toExactThree_steps (word : List Bool) :
    let f := toFormula word
    let renamed := f.denseRename
    let chain := Chain.chainThree renamed
    (toExactThreeComputableInPolyTime.outputsFun word).steps =
      ((encodeComputableInPolyTime.outputsFun chain).steps +
        (4 * chain.encode.length + 4 +
          (BinaryConvert.computableInPolyTime.outputsFun chain).steps)) +
      (4 * (Unary.encode chain).length + 4 +
        ((ChainMachine.computableInPolyTime.outputsFun renamed).steps +
          (4 * (Unary.encode renamed).length + 4 +
            (DenseFormulaRename.computableInPolyTime.outputsFun f).steps))) +
      (4 * f.encode.length + 4 + (computableInPolyTime.outputsFun word).steps) := by
  intro f renamed chain
  let split := compositionComputableInPolyTime _ _ _ _ _
    DenseFormulaRename.computableInPolyTime ChainMachine.computableInPolyTime
  let emit := compositionComputableInPolyTime _ _ _ _ _
    BinaryConvert.computableInPolyTime encodeComputableInPolyTime
  let outer := compositionComputableInPolyTime _ _ _ _ _
    computableInPolyTime typedToExactThreeWordComputableInPolyTime
  -- The raw witness uses a tighter polynomial for this same machine.
  have agree := MachineRuntime.outputs_steps_eq
    (toExactThreeComputableInPolyTime.outputsFun word).toTM2Outputs
    (outer.outputsFun word).toTM2Outputs
  refine agree.trans ((compositionComputableInPolyTime_steps computableInPolyTime
    typedToExactThreeWordComputableInPolyTime word).trans ?_)
  refine congrArg (· + (4 * f.encode.length + 4 + (computableInPolyTime.outputsFun word).steps)) ?_
  refine (compositionComputableInPolyTime_steps split emit f).trans ?_
  exact congrArg₂ Nat.add
    (compositionComputableInPolyTime_steps BinaryConvert.computableInPolyTime
      encodeComputableInPolyTime chain)
    (congrArg (4 * (Unary.encode chain).length + 4 + ·)
      (compositionComputableInPolyTime_steps DenseFormulaRename.computableInPolyTime
        ChainMachine.computableInPolyTime f))

/-- Transferring the dense unary word into the chain splitter alone costs
four steps per symbol and four fixed steps. -/
theorem toExactThree_unary_transfer_le_steps (word : List Bool) :
    4 * (Unary.encode (toFormula word).denseRename).length + 4 ≤
      (toExactThreeComputableInPolyTime.outputsFun word).steps := by
  rw [toExactThree_steps]
  apply Nat.le_add_right_of_le
  apply Nat.le_add_left_of_le
  apply Nat.le_add_left_of_le
  apply Nat.le_add_left_of_le
  exact Nat.le_add_right _ _

/-- For every binary budget from four bits, the greatest fitting paired
clause uses more than half the budget and forces `B² ≤ T · natWireSize(B)²`
on the sequential machine, with no per-step push factor. -/
theorem exists_positivePairedRange_toExactThree_steps_lower_in_budget (budget : ℕ)
    (fits : 4 ≤ budget) :
    ∃ n : ℕ, let word := Formula.encode [Clause.positivePairedRange n]
      word.length ≤ budget ∧ budget < 2 * word.length ∧
        budget ^ 2 ≤ (toExactThreeComputableInPolyTime.outputsFun word).steps *
          BinaryNatLists.natWireSize budget ^ 2 := by
  obtain ⟨n, _, within, half, over⟩ :=
    Formula.exists_positivePairedRange_bracketing_budget 0 budget fits
  refine ⟨n, within, half, ?_⟩
  have size :=
    Formula.denseRename_positivePairedRange_unary_length_lower_of_budget n budget fits over
  have transfer :=
    toExactThree_unary_transfer_le_steps (Formula.encode [Clause.positivePairedRange n])
  rw [toFormula_encode] at transfer
  exact size.trans (Nat.mul_le_mul_right _ ((Nat.le_add_right _ 4).trans transfer))

end LeanNPHardness.MachineAdapters.RawCNF
