import LeanNPHardness.CNFPairedClauseSize
import LeanNPHardness.CNFRenaming

/-!
# Unary intermediate size for the paired positive clause

The binary input contains one clause with names `0, 0, 1, 1, …` truncated
at width `n`. Dense renaming preserves this order. Count the actual unary
symbols, including each sign and the final clause marker, and compare their
number with the length of the original canonical binary input.
-/

namespace LeanNPHardness.CNF.Formula

open BinaryNatLists

/-- Removing duplicate names from the paired range retains one copy of each in order. -/
theorem variableDictionary_positivePairedRange (n : ℕ) :
    variableDictionary [Clause.positivePairedRange n] = List.range ((n + 1) / 2) := by
  let names := (List.range n).map fun i => i / 2
  have dict : variableDictionary [Clause.positivePairedRange n] = names.dedup := by
    simp [variableDictionary, vars, Clause.vars, Clause.positivePairedRange, names,
      Function.comp_def, Literal.var]
  rw [dict]
  have ordered : names.Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (List.pairwise_le_range.imp fun h => Nat.div_le_div_right h)
  have strict := (ordered.sublist names.dedup_sublist).sortedLE.sortedLT_of_nodup
    (List.nodup_dedup names)
  apply strict.eq_of_mem_iff (List.sortedLT_range _)
  intro x
  simp only [List.mem_dedup, names, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro hx
    exact ⟨2 * x, by omega, by omega⟩

/-- Dense lookup on the paired range leaves all source occurrences intact. -/
theorem denseRename_positivePairedRange (n : ℕ) :
    denseRename [Clause.positivePairedRange n] = [Clause.positivePairedRange n] := by
  simp only [denseRename, rename, Clause.positivePairedRange, List.map_cons, List.map_nil,
    List.map_map, List.cons.injEq, and_true]
  apply List.map_congr_left
  intro i hi
  change Literal.positive (denseIndex [Clause.positivePairedRange n] (i / 2)) =
    Literal.positive (i / 2)
  rw [denseIndex, variableDictionary_positivePairedRange]
  have lt := List.mem_range.mp hi
  have pos : i / 2 < (List.range ((n + 1) / 2)).length := by simp only [List.length_range]; omega
  simpa only [List.getElem_range] using
    congrArg Literal.positive (List.nodup_range.idxOf_getElem (i / 2) pos)

private theorem pairedLiteralLengthSum (n : ℕ) :
    ((List.range n).map fun i => i / 2 + 1).sum = (n / 2 + 1) * ((n + 1) / 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [show (n + 1 + 1) / 2 = n / 2 + 1 by omega]
    by_cases evenStep : (n + 1) / 2 = n / 2
    · rw [evenStep]; ring
    · rw [show (n + 1) / 2 = n / 2 + 1 by omega]; ring

/-- Widths `2m` and `2m+1` use `m(m+1)+1` and `(m+1)²+1` unary symbols. -/
theorem denseRename_positivePairedRange_unary_length (n : ℕ) :
    (Unary.encode (denseRename [Clause.positivePairedRange n])).length =
      (n / 2 + 1) * ((n + 1) / 2) + 1 := by
  rw [denseRename_positivePairedRange]
  simpa [Unary.encode, Unary.encodeClause, Clause.positivePairedRange, List.length_flatMap,
    List.map_map, Function.comp_def, Unary.encodeLiteral] using
    pairedLiteralLengthSum n

/-- For an input of `N` bits and an intermediate of `U` symbols,
`(N - 3)² ≤ 4 U (natWireSize N)²`. The three bits are the outer singleton header. -/
theorem denseRename_positivePairedRange_unary_length_lower (n : ℕ) :
    let F : Formula ℕ := [Clause.positivePairedRange n]
    let N := F.encode.length
    (N - 3) ^ 2 ≤ 4 * (Unary.encode F.denseRename).length * natWireSize N ^ 2 := by
  intro F N
  have width : n ≤ N := by
    simpa [F, N, encode_length, vars, Clause.vars] using F.vars_length_le_encodedSize
  have frames := List.sum_le_sum (l := List.range n)
    (f := fun i => natWireSize (2 * (i / 2))) (g := fun _ => natWireSize n)
    (fun i hi => natWireSize_mono (by have := List.mem_range.mp hi; omega))
  simp only [List.map_const', List.sum_const_nat, List.length_range] at frames
  have source : N - 3 ≤ (n + 1) * natWireSize N := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left (n + 1) (natWireSize_mono width))
    dsimp [N, F]
    rw [encode_positivePairedRange_length, Nat.add_mul, Nat.one_mul]
    omega
  have square : (n + 1) ^ 2 ≤ 4 * (Unary.encode F.denseRename).length := by
    dsimp [F]
    rw [denseRename_positivePairedRange_unary_length]
    obtain he | ho : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
    · rw [show (n + 1) / 2 = n / 2 by omega]
      nth_rw 1 [he]
      ring_nf
      omega
    · rw [show (n + 1) / 2 = n / 2 + 1 by omega]
      nth_rw 1 [ho]
      ring_nf
      omega
  calc
    _ ≤ ((n + 1) * natWireSize N) ^ 2 := Nat.pow_le_pow_left source _
    _ = (n + 1) ^ 2 * natWireSize N ^ 2 := Nat.mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_right _ square

end LeanNPHardness.CNF.Formula
