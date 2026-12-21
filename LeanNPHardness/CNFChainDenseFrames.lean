import LeanNPHardness.CNFChainFreshFrames

/-!
# Doubled dense literal frames in a single clause

The chain writes one doubled source literal per occurrence. For a clause
with at most two occurrences of any name, their total framed binary length
is at most the original literal payload plus six bits per occurrence.
-/

namespace LeanNPHardness.CNF.Chain

open BinaryNatLists

/-- In a sorted list whose support is an initial interval, each smaller
name needs a distinct place in the prefix before position `i`. -/
private theorem name_le_index (xs : List ℕ) (sorted : xs.SortedLE)
    (initial : ∀ x ∈ xs, ∀ y < x, y ∈ xs) (i : ℕ) (hi : i < xs.length) :
    xs[i] ≤ i := by
  have subset : List.range xs[i] ⊆ xs.take i := by
    intro y hy
    have lt := List.mem_range.mp hy
    obtain ⟨j, hj, eq⟩ := List.getElem_of_mem (initial xs[i] (List.getElem_mem hi) y lt)
    have before : j < i := by
      by_contra! later
      have le := sorted.getElem_le_getElem_of_le (hi := hi) (hj := hj) later
      omega
    exact List.mem_take_iff_getElem.mpr ⟨j, by omega, eq⟩
  simpa [Nat.min_eq_left hi.le] using (List.nodup_range.subperm subset).length_le

/-- Sum of the framed codes of the doubled, densely renamed source literals.
The dictionary is the actual dictionary of the singleton formula. The width
and payload on the right count all original occurrences, across both signs. -/
theorem doubledDenseFrameSum_le_of_count_le_two (c : Clause ℕ) (counts : ∀ x, c.vars.count x ≤ 2) :
    (c.map fun l => natWireSize ((l.rename (Formula.denseIndex [c])).double.toNat)).sum ≤
      (c.map fun l => natWireSize l.toNat).sum + 6 * c.length := by
  let F : Formula ℕ := [c]
  let xs := F.denseRename.vars.mergeSort (· ≤ ·)
  have perm : xs.Perm F.denseRename.vars := List.mergeSort_perm _ _
  have denseVars : F.denseRename.vars = c.map (fun l => F.denseIndex l.var) := by
    rw [Formula.denseRename, Formula.vars_rename]
    simp [F, Formula.vars, Clause.vars, List.map_map, Function.comp_def]
  have len : xs.length = c.length := by simpa [denseVars] using perm.length_eq
  have initial (x : ℕ) (hx : x ∈ xs) (y : ℕ) (hy : y < x) : y ∈ xs := by
    rw [perm.mem_iff, Formula.mem_vars_denseRename] at hx ⊢
    exact hy.trans hx
  let w := fun x => natWireSize (4 * x + 1)
  have sortedBound : (xs.map w).sum ≤
      ((List.range c.length).map fun i => natWireSize (2 * (i / 2)) + 6).sum := by
    apply List.Forall₂.sum_le_sum
    apply List.forall₂_of_length_eq_of_get (by simp [len])
    intro i hi hj
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have rank := name_le_index xs List.sortedLE_mergeSort initial i (by simpa using hi)
    exact natWireSize_le_add_of_lt_shift (k := 3) (by omega)
  have signs := List.sum_le_sum (l := c)
    (f := fun l => natWireSize ((l.rename F.denseIndex).double.toNat))
    (g := fun l => w (F.denseIndex l.var)) (fun l _ => by
      apply natWireSize_mono
      cases l <;> simp only [Literal.rename, Literal.double, Literal.toNat, Literal.var] <;> omega)
  rw [(perm.map w).sum_nat, denseVars, List.map_map, List.sum_map_add, List.map_const',
    List.sum_const_nat, List.length_range, Nat.mul_comm c.length 6] at sortedBound
  have input := c.pairedFrameSum_le_of_count_le_two counts
  exact signs.trans (sortedBound.trans (Nat.add_le_add_right input _))

end LeanNPHardness.CNF.Chain
