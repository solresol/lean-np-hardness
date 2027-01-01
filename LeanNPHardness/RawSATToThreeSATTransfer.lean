import LeanNPHardness.MachineCompositionSteps
import LeanNPHardness.RawSATToThreeSAT
import LeanNPHardness.CNFChainUnarySize

/-!
# Unary transfers in the sequential raw SAT to exact 3-SAT machine

Both the dense formula and its exact-three chain cross stack boundaries
in unary. The step bounds here concern this implementation.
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

/-- The transfers out of and into the chain splitter each cost four steps
per symbol and four fixed steps, even on the fallback for malformed input. -/
theorem toExactThree_unary_transfers_le_steps (word : List Bool) :
    let f := (toFormula word).denseRename
    4 * (Unary.encode (Chain.chainThree f)).length + 4 +
      (4 * (Unary.encode f).length + 4) ≤ (toExactThreeComputableInPolyTime.outputsFun word).steps := by
  intro f
  rw [toExactThree_steps]
  apply Nat.le_add_right_of_le
  apply Nat.le_add_left_of_le
  apply Nat.add_le_add (Nat.le_refl _)
  apply Nat.le_add_left_of_le
  exact Nat.le_add_right _ _

/-- The cost of transferring just the dense unary word into the chain splitter. -/
theorem toExactThree_unary_transfer_le_steps (word : List Bool) :
    4 * (Unary.encode (toFormula word).denseRename).length + 4 ≤
      (toExactThreeComputableInPolyTime.outputsFun word).steps :=
  (Nat.le_add_left _ _).trans (toExactThree_unary_transfers_le_steps word)

/-- Both unary transfers together cost at least `44U + 88n + 236` steps
on the paired clause of width `n` and dense unary length `U`. -/
theorem positivePairedRange_toExactThree_steps_ge (n : ℕ) :
    let f : Formula ℕ := [Clause.positivePairedRange n]
    44 * (Unary.encode f.denseRename).length + 88 * n + 236 ≤
      (toExactThreeComputableInPolyTime.outputsFun f.encode).steps := by
  intro f
  have transfer := toExactThree_unary_transfers_le_steps f.encode
  rw [toFormula_encode] at transfer
  refine Nat.le_trans ?_ transfer
  have size := Chain.unary_chainThree_positivePairedRange_length_lower n
  dsimp only [f] at *
  omega

/-- For every binary budget from four bits, the greatest fitting paired
clause uses more than half the budget. Charging both unary transfers gives
`11 B² ≤ T · natWireSize(B)²` for the sequential machine's actual time. -/
theorem exists_positivePairedRange_toExactThree_steps_lower_in_budget_both_transfers
    (budget : ℕ) (fits : 4 ≤ budget) :
    ∃ n : ℕ, let word := Formula.encode [Clause.positivePairedRange n]
      word.length ≤ budget ∧ budget < 2 * word.length ∧
        11 * budget ^ 2 ≤ (toExactThreeComputableInPolyTime.outputsFun word).steps *
          BinaryNatLists.natWireSize budget ^ 2 := by
  obtain ⟨n, _, within, half, over⟩ :=
    Formula.exists_positivePairedRange_bracketing_budget 0 budget fits
  refine ⟨n, within, half, ?_⟩
  have size :=
    Formula.denseRename_positivePairedRange_unary_length_lower_of_budget n budget fits over
  refine (Nat.mul_le_mul_left 11 size).trans ?_
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans (positivePairedRange_toExactThree_steps_ge n)))

/-- The original single-transfer estimate follows on the same input. -/
theorem exists_positivePairedRange_toExactThree_steps_lower_in_budget (budget : ℕ)
    (fits : 4 ≤ budget) :
    ∃ n : ℕ, let word := Formula.encode [Clause.positivePairedRange n]
      word.length ≤ budget ∧ budget < 2 * word.length ∧
        budget ^ 2 ≤ (toExactThreeComputableInPolyTime.outputsFun word).steps *
          BinaryNatLists.natWireSize budget ^ 2 := by
  obtain ⟨n, within, half, lower⟩ :=
    exists_positivePairedRange_toExactThree_steps_lower_in_budget_both_transfers budget fits
  exact ⟨n, within, half, (Nat.le_mul_of_pos_left _ (by decide : 0 < 11)).trans lower⟩

end LeanNPHardness.MachineAdapters.RawCNF
