import LeanNPHardness.CNFChain
import LeanNPHardness.CNFPairedClauseSize
import LeanNPHardness.CNFRenaming

/-!
# Fresh literal frames in the links of a single clause

Each link writes a doubled source literal followed by a negative fresh literal
and a positive fresh literal. Only the first of these three frames depends on
the source literal. The fresh-frame budget below counts occurrences of a name
across both signs.
-/

namespace LeanNPHardness.CNF.Chain

open BinaryNatLists

/-- Bits for the two fresh literal frames in the row emitted by `chain p`. -/
def freshPairSize (p : ℕ) : ℕ :=
  natWireSize (2 * (p + 2) + 1) + natWireSize (2 * p)

/-- Exact size of the link rows starting at position `i` of a single clause.
Each row contributes five header bits, a doubled source frame and a fresh pair. -/
theorem chain_encodedSize_from_position (i : ℕ) (c : Clause ℕ) :
    ((chain (2 * i + 3) c).map Clause.encodedSize).sum =
      5 * c.length + (c.map fun l => natWireSize l.double.toNat).sum +
        ((List.range' i c.length).map fun j => freshPairSize (2 * j + 3)).sum := by
  induction c generalizing i with
  | nil => simp [chain]
  | cons l ls ih =>
    have rest := ih (i + 1)
    rw [show 2 * (i + 1) + 3 = 2 * i + 3 + 2 by omega] at rest
    simp only [chain, List.length_cons, List.map_cons, List.sum_cons, List.range'_succ, rest]
    simp only [Clause.encodedSize, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, Literal.toNat, freshPairSize,
      show natWireSize 3 = 5 from rfl]
    omega

/-- At position `i` the two fresh frames together cost at most sixteen bits more
than two copies of the paired reference frame. Equality is possible at `i = 1`. -/
theorem freshPairSize_le_paired (i : ℕ) :
    freshPairSize (2 * i + 3) ≤ 2 * natWireSize (2 * (i / 2)) + 16 := by
  have next := natWireSize_le_add_of_lt_shift (b := 2 * (i / 2)) (k := 4)
    (x := 2 * (2 * i + 3 + 2) + 1) (by omega)
  have prev := natWireSize_mono (show 2 * (2 * i + 3) ≤ 2 * (2 * i + 3 + 2) + 1 by omega)
  unfold freshPairSize
  omega

/-- The fresh frames in all links cost at most twice the original packed
literal payload plus sixteen bits per occurrence, including width zero. -/
theorem freshPairSize_sum_le_of_count_le_two (c : Clause ℕ) (counts : ∀ x, c.vars.count x ≤ 2) :
    ((List.range c.length).map fun i => freshPairSize (2 * i + 3)).sum ≤
      2 * (c.map fun l => natWireSize l.toNat).sum + 16 * c.length := by
  have links := List.sum_le_sum (l := List.range c.length)
    (f := fun i => freshPairSize (2 * i + 3)) (g := fun i => 2 * natWireSize (2 * (i / 2)) + 16)
    (fun i _ => freshPairSize_le_paired i)
  rw [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_const_nat,
    List.length_range, Nat.mul_comm c.length 16] at links
  have input := Formula.encode_positivePairedRange_length_le_singleton c counts
  rw [Formula.encode_positivePairedRange_length, Formula.encode_length, Formula.encodedSize_eq] at input
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Clause.encodedSize, show natWireSize 1 = 3 from rfl] at input
  omega

/-- Budget for the emitted link rows after any variable renaming, in particular
the clause's dense renaming. The doubled, renamed literal frames are counted exactly. -/
theorem chain_rename_encodedSize_le_of_count_le_two (c : Clause ℕ) (rename : ℕ → ℕ)
    (counts : ∀ x, c.vars.count x ≤ 2) :
    ((chain 3 (c.map (Literal.rename rename))).map Clause.encodedSize).sum ≤
      (c.map fun l => natWireSize ((l.rename rename).double.toNat)).sum +
        2 * (c.map fun l => natWireSize l.toNat).sum + 21 * c.length := by
  have rows := chain_encodedSize_from_position 0 (c.map (Literal.rename rename))
  simp only [Nat.mul_zero, Nat.zero_add, List.length_map, List.map_map, Function.comp_def,
    ← List.range_eq_range'] at rows
  rw [rows]
  have fresh := freshPairSize_sum_le_of_count_le_two c counts
  omega

end LeanNPHardness.CNF.Chain
