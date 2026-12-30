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

private theorem pairedUnaryLower (n bits frame : ℕ) (source : bits ≤ (n + 1) * frame) :
    let F : Formula ℕ := [Clause.positivePairedRange n]
    bits ^ 2 ≤ 4 * (Unary.encode F.denseRename).length * frame ^ 2 := by
  intro F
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
    _ ≤ ((n + 1) * frame) ^ 2 := Nat.pow_le_pow_left source _
    _ = (n + 1) ^ 2 * frame ^ 2 := Nat.mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_right _ square

/-- For an input of `N` bits and an intermediate of `U` symbols,
`(N - 3)² ≤ 4 U (natWireSize N)²`. The three bits are the outer singleton header. -/
theorem denseRename_positivePairedRange_unary_length_lower (n : ℕ) :
    let F : Formula ℕ := [Clause.positivePairedRange n]
    let N := F.encode.length
    (N - 3) ^ 2 ≤ 4 * (Unary.encode F.denseRename).length * natWireSize N ^ 2 := by
  intro F N
  have width : n ≤ N := by
    simpa [F, N, encode_length, vars, Clause.vars] using F.vars_length_le_encodedSize
  have input : N ≤ 3 + (n + 1) * natWireSize n := encode_positivePairedRange_length_le n
  apply pairedUnaryLower n
  apply Nat.le_trans _ (Nat.mul_le_mul_left (n + 1) (natWireSize_mono width))
  omega

/-- If the next width exceeds a budget `B ≥ 4`, the current width already
produces `U` unary symbols satisfying `B² ≤ 4 U (natWireSize B)²`. -/
theorem denseRename_positivePairedRange_unary_length_lower_of_budget (n budget : ℕ)
    (fits : 4 ≤ budget)
    (over : budget < (Formula.encode [Clause.positivePairedRange (n + 1)]).length) :
    let F : Formula ℕ := [Clause.positivePairedRange n]
    budget ^ 2 ≤ 4 * (Unary.encode F.denseRename).length * natWireSize budget ^ 2 :=
  pairedUnaryLower n budget _ (positivePairedRange_budget_lt_mul_natWireSize n budget fits over).le

/-- At every paired width at least `2 · 4^(6s+t+2)`, the unary output
exceeds `sN+t` for the original binary length `N`. -/
theorem positivePairedRange_unary_length_gt_affine_of_width (slope intercept n : ℕ)
    (large : 2 * 4 ^ (6 * slope + intercept + 2) ≤ n) :
    let F : Formula ℕ := [Clause.positivePairedRange n]
    slope * F.encode.length + intercept < (Unary.encode F.denseRename).length := by
  intro F
  -- Group widths by pairs of binary digits: 2 · 4^k ≤ n < 8 · 4^k.
  let k := (n.size - 2) / 2
  have digits : 2 * (6 * slope + intercept + 2) + 1 < n.size := by
    apply Nat.lt_size.mpr
    rw [pow_succ', pow_mul]
    exact large
  have hk : 6 * slope + intercept + 2 ≤ k := by dsimp [k]; omega
  have half : 2 ^ (2 * k) ≤ n / 2 := by
    have h := Nat.lt_size.mp (show 2 * k + 1 < n.size by dsimp [k]; omega)
    rw [pow_succ'] at h
    omega
  have frame : natWireSize n ≤ 4 * k + 7 := by
    rw [natWireSize, encodeNat_length_eq_size]
    dsimp [k]
    omega
  let m := n / 2
  have input : F.encode.length ≤ (m + 1) * (8 * k + 17) := calc
    _ ≤ 3 + (n + 1) * natWireSize n := encode_positivePairedRange_length_le n
    _ ≤ 3 * (m + 1) + (2 * (m + 1)) * (4 * k + 7) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul (by dsimp [m]; omega) frame)
    _ = _ := by ring
  have factor : slope * (8 * k + 17) + intercept ≤ m := by
    apply Nat.le_trans _ ((Nat.two_mul_sq_add_one_le_two_pow_two_mul k).trans half)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd]
    ring_nf
    omega
  calc
    slope * F.encode.length + intercept ≤
        slope * ((m + 1) * (8 * k + 17)) + intercept * (m + 1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ input) (Nat.le_mul_of_pos_right _ (by omega))
    _ = (m + 1) * (slope * (8 * k + 17) + intercept) := by ring
    _ ≤ (m + 1) * ((n + 1) / 2) :=
      Nat.mul_le_mul_left _ (factor.trans (by dsimp [m]; omega))
    _ < _ := by rw [denseRename_positivePairedRange_unary_length]; exact Nat.lt_succ_self _

/-- Every affine function of the binary input length is exceeded by the unary
output on an even paired width. The half-width is a power of four. -/
theorem exists_positivePairedRange_unary_length_gt_affine (slope intercept : ℕ) :
    ∃ m : ℕ, let F : Formula ℕ := [Clause.positivePairedRange (2 * m)]
      slope * F.encode.length + intercept < (Unary.encode F.denseRename).length := by
  exact ⟨4 ^ (6 * slope + intercept + 2),
    positivePairedRange_unary_length_gt_affine_of_width slope intercept _ (Nat.le_refl _)⟩

end LeanNPHardness.CNF.Formula
