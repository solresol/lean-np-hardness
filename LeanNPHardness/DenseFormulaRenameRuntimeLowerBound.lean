import LeanNPHardness.CNFPairedUnarySize
import LeanNPHardness.MachineRuntimeBounds

/-!
# Halting steps for binary-to-unary dense renaming

The binary input alphabet has two symbols and the unary CNF alphabet has four.
Every finite TM2 computing the encoded map therefore starts with an empty output
stack. On the paired positive range, the exact emitted symbol count gives a
lower bound on actual steps in clause width, original input bits and bit budget.
-/

namespace LeanNPHardness.MachineAdapters.DenseFormulaRename

open CNF MachineRuntime

variable (computer : TM2Computable Formula.finEncoding Unary.finEncoding Formula.denseRename)

/-- Charge every symbol of the materialized unary formula to the machine's pushes. -/
theorem unary_length_le_steps_mul_pushBound (F : Formula ℕ) :
    (Unary.encode F.denseRename).length ≤
      (computer.outputsFun F).steps * machinePushBound computer.tm := by
  have separate : computer.tm.k₁ ≠ computer.tm.k₀ := by
    intro same
    let e : Unary.Sym ≃ Bool := computer.outputAlphabet.symm.trans
      ((Equiv.cast (congrArg computer.tm.Γ same)).trans computer.inputAlphabet)
    exact (by decide : Fintype.card Unary.Sym ≠ Fintype.card Bool) (Fintype.card_congr e)
  simpa only [List.length_map, Unary.finEncoding_encode] using
    outputs_output_length_le_of_ne separate (computer.outputsFun F)

/-- At width `2m` charge `m(m+1)+1` pushes, and at width `2m+1` charge `(m+1)²+1`. -/
theorem positivePairedRange_steps_ge (n : ℕ) :
    let F : Formula ℕ := [Clause.positivePairedRange n]
    (n / 2 + 1) * ((n + 1) / 2) + 1 ≤
      (computer.outputsFun F).steps * machinePushBound computer.tm := by
  simpa only [Formula.denseRename_positivePairedRange_unary_length] using
    unary_length_le_steps_mul_pushBound computer [Clause.positivePairedRange n]

/-- For `N` original binary input bits, `T` actual steps and per-step push bound `K`,
`(N−3)² ≤ 4 T K · natWireSize(N)²`. -/
theorem positivePairedRange_steps_lower_of_input_length (n : ℕ) :
    let F : Formula ℕ := [Clause.positivePairedRange n]
    let N := F.encode.length
    (N - 3) ^ 2 ≤ 4 * ((computer.outputsFun F).steps * machinePushBound computer.tm) *
      BinaryNatLists.natWireSize N ^ 2 := by
  intro F N
  exact (Formula.denseRename_positivePairedRange_unary_length_lower n).trans
    (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 4 (unary_length_le_steps_mul_pushBound computer F)))

/-- A paired clause that fits and uses more than half the bit budget forces
`(B−6)² ≤ 16 T K · natWireSize(B)²` in terms of the supplied budget `B`. -/
theorem positivePairedRange_steps_lower_of_budget (n budget : ℕ)
    (within : (Formula.encode [Clause.positivePairedRange n]).length ≤ budget)
    (half : budget < 2 * (Formula.encode [Clause.positivePairedRange n]).length) :
    let F : Formula ℕ := [Clause.positivePairedRange n]
    (budget - 6) ^ 2 ≤ 16 * ((computer.outputsFun F).steps * machinePushBound computer.tm) *
      BinaryNatLists.natWireSize budget ^ 2 := by
  intro F
  let N := F.encode.length
  let TK := (computer.outputsFun F).steps * machinePushBound computer.tm
  change budget < 2 * N at half
  have shift : budget - 6 ≤ 2 * (N - 3) := by omega
  calc
    _ ≤ (2 * (N - 3)) ^ 2 := Nat.pow_le_pow_left shift 2
    _ = 4 * (N - 3) ^ 2 := Nat.mul_pow ..
    _ ≤ 4 * (4 * TK * BinaryNatLists.natWireSize N ^ 2) :=
      Nat.mul_le_mul_left 4 (positivePairedRange_steps_lower_of_input_length computer n)
    _ = 16 * TK * BinaryNatLists.natWireSize N ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (BinaryNatLists.natWireSize_mono within) 2)

/-- Every budget from four bits admits one paired input forcing the squared
step bound on every finite TM2 that computes binary-to-unary dense renaming. -/
theorem exists_positivePairedRange_steps_lower_in_budget (budget : ℕ) (fits : 4 ≤ budget) :
    ∃ n : ℕ, let F : Formula ℕ := [Clause.positivePairedRange n]
      F.encode.length ≤ budget ∧ budget < 2 * F.encode.length ∧
        ∀ M : TM2Computable Formula.finEncoding Unary.finEncoding Formula.denseRename,
          (budget - 6) ^ 2 ≤ 16 * ((M.outputsFun F).steps * machinePushBound M.tm) *
            BinaryNatLists.natWireSize budget ^ 2 := by
  obtain ⟨n, within, half⟩ := Formula.exists_positivePairedRange_length_in_budget budget fits
  exact ⟨n, within, half, fun M => positivePairedRange_steps_lower_of_budget M n budget within half⟩

/-- For every bit budget `B ≥ 4`, choose one paired input before the machine.
The next width would exceed `B`, so the full budget satisfies
`B² ≤ 4 T K · natWireSize(B)²` for every dense-renaming TM2. -/
theorem exists_positivePairedRange_steps_lower_in_budget_unshifted (budget : ℕ)
    (fits : 4 ≤ budget) :
    ∃ n : ℕ, let F : Formula ℕ := [Clause.positivePairedRange n]
      F.encode.length ≤ budget ∧ budget < 2 * F.encode.length ∧
        ∀ M : TM2Computable Formula.finEncoding Unary.finEncoding Formula.denseRename,
          budget ^ 2 ≤ 4 * ((M.outputsFun F).steps * machinePushBound M.tm) *
            BinaryNatLists.natWireSize budget ^ 2 := by
  obtain ⟨n, _, within, half, over⟩ :=
    Formula.exists_positivePairedRange_bracketing_budget 0 budget fits
  refine ⟨n, within, half, fun M => ?_⟩
  have size := Formula.denseRename_positivePairedRange_unary_length_lower_of_budget n budget fits over
  have pushes := unary_length_le_steps_mul_pushBound M [Clause.positivePairedRange n]
  exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 pushes))

/-- Every paired width from the stated threshold onward takes more than
`slope * N + intercept` halting steps, where `N` is the binary input length. -/
theorem positivePairedRange_steps_gt_affine_of_width (slope intercept n : ℕ)
    (large : let K := machinePushBound computer.tm
      2 * 4 ^ (6 * (slope * K) + intercept * K + 2) ≤ n) :
    let F : Formula ℕ := [Clause.positivePairedRange n]
    slope * F.encode.length + intercept < (computer.outputsFun F).steps := by
  intro F
  let K := machinePushBound computer.tm
  apply Nat.lt_of_mul_lt_mul_right (a := K)
  calc
    (slope * F.encode.length + intercept) * K =
        (slope * K) * F.encode.length + intercept * K := by ring
    _ < (Unary.encode F.denseRename).length :=
      Formula.positivePairedRange_unary_length_gt_affine_of_width (slope * K) (intercept * K) n large
    _ ≤ (computer.outputsFun F).steps * K := unary_length_le_steps_mul_pushBound computer F

/-- For every fixed dense-renaming TM2, some even paired clause takes more
actual halting steps than the given affine bound in its binary input length. -/
theorem exists_positivePairedRange_steps_gt_affine (slope intercept : ℕ) :
    ∃ m : ℕ, let F : Formula ℕ := [Clause.positivePairedRange (2 * m)]
      slope * F.encode.length + intercept < (computer.outputsFun F).steps := by
  let K := machinePushBound computer.tm
  exact ⟨4 ^ (6 * (slope * K) + intercept * K + 2),
    positivePairedRange_steps_gt_affine_of_width computer slope intercept _ (Nat.le_refl _)⟩

/-- Once the paired width threshold for twice the slope fits in the bit budget,
some paired input uses more than half the budget and takes more than
`slope * budget + intercept` actual halting steps. -/
theorem exists_positivePairedRange_steps_gt_affine_in_budget (slope intercept budget : ℕ)
    (fits : let K := machinePushBound computer.tm
      let minWidth := 2 * 4 ^ (6 * ((2 * slope) * K) + intercept * K + 2)
      (Formula.encode [Clause.positivePairedRange minWidth]).length ≤ budget) :
    ∃ n : ℕ, let F : Formula ℕ := [Clause.positivePairedRange n]
      F.encode.length ≤ budget ∧ budget < 2 * F.encode.length ∧
        slope * budget + intercept < (computer.outputsFun F).steps := by
  let K := machinePushBound computer.tm
  let minWidth := 2 * 4 ^ (6 * ((2 * slope) * K) + intercept * K + 2)
  obtain ⟨n, large, within, half⟩ :=
    Formula.exists_positivePairedRange_length_in_budget_of_width minWidth budget fits
  refine ⟨n, within, half, ?_⟩
  let N := (Formula.encode [Clause.positivePairedRange n]).length
  calc
    slope * budget + intercept ≤ slope * (2 * N) + intercept :=
      Nat.add_le_add_right (Nat.mul_le_mul_left slope half.le) intercept
    _ = (2 * slope) * N + intercept := by ac_rfl
    _ < _ := positivePairedRange_steps_gt_affine_of_width computer (2 * slope) intercept n large

end LeanNPHardness.MachineAdapters.DenseFormulaRename
