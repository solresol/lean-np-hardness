import LeanNPHardness.RawSATToThreeSAT

/-!
# Binary output size of the raw SAT to exact 3-SAT reduction

The chain has one row per literal occurrence, three more per source clause and
two closing rows. Dense renaming bounds the doubled input variables, and the
chain's final fresh index bounds every auxiliary variable. Each output row
therefore needs only three logarithmic-size literal frames and a five-bit header.
-/

namespace LeanNPHardness
open CNF BinaryNatLists

namespace CNF.Chain

private theorem chain_length (p : ℕ) (c : Clause ℕ) : (chain p c).length = c.length := by
  induction c generalizing p with
  | nil => rfl
  | cons l c ih => simp [chain, ih]

private theorem out_length (v : ℕ) (f : Formula ℕ) :
    (out v f).length = f.vars.length + 3 * f.length + 2 := by
  induction f generalizing v with
  | nil => rfl
  | cons c f ih =>
    simp only [out, List.length_append, block, List.length_cons, chain_length,
      List.length_nil, ih, Formula.vars, List.flatMap_cons, Clause.vars, List.length_map]
    omega

/-- Clause and literal multiplicities both contribute to the exact output count. -/
theorem chainThree_length (f : Formula ℕ) :
    (chainThree f).length = f.vars.length + 3 * f.length + 2 :=
  out_length 1 f

private theorem chain_vars_le (p bound : ℕ) (c : Clause ℕ)
    (original : ∀ l ∈ c, 2 * l.var ≤ bound) (fresh : p + 2 * c.length ≤ bound) :
    ∀ row ∈ chain p c, ∀ l ∈ row, l.var ≤ bound := by
  induction c generalizing p with
  | nil => simp [chain]
  | cons l c ih =>
    simp only [List.forall_mem_cons] at original
    simp only [List.length_cons] at fresh
    have rest := ih (p + 2) original.2 (by omega)
    simp only [chain, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, Literal.var_double]
    refine ⟨⟨original.1, ?_, ?_⟩, rest⟩ <;> simp only [Literal.var] <;> omega

private theorem out_vars_le (v bound : ℕ) (f : Formula ℕ)
    (original : ∀ c ∈ f, ∀ l ∈ c, 2 * l.var ≤ bound)
    (fresh : v + 2 * f.vars.length + 4 * f.length + 2 ≤ bound) :
    ∀ row ∈ out v f, ∀ l ∈ row, l.var ≤ bound := by
  induction f generalizing v with
  | nil =>
    simp only [Formula.vars, List.flatMap_nil, List.length_nil] at fresh
    simp [out, tail, Literal.var]
    omega
  | cons c f ih =>
    simp only [List.forall_mem_cons] at original
    simp only [Formula.vars, List.flatMap_cons, List.length_append, Clause.vars,
      List.length_map, List.length_cons] at fresh
    have body := chain_vars_le (v + 2) bound c original.1 (by omega)
    have rest := ih (v + 2 * (c.length + 2)) original.2 (by
      simp only [Formula.vars]
      omega)
    rw [out, List.forall_mem_append]
    refine ⟨?_, rest⟩
    simp only [block, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, List.forall_mem_append]
    refine ⟨?_, ?_, body, ?_⟩ <;> simp only [Literal.var] <;> omega

/-- The highest fresh variable is the final tail index. Doubled dictionary
indices also fit below this bound, even for sparse source names. -/
theorem chainThree_dense_var_le (f : Formula ℕ) :
    ∀ row ∈ chainThree f.denseRename, ∀ l ∈ row,
      l.var ≤ 2 * f.vars.length + 4 * f.length + 3 := by
  apply out_vars_le
  · intro row hr l hl
    have occurs : l.var ∈ f.denseRename.vars :=
      List.mem_flatMap.mpr ⟨row, hr, List.mem_map.mpr ⟨l, hl, rfl⟩⟩
    have := (f.denseRename_var_lt _ occurs).trans_le f.variableDictionary_length_le
    omega
  · simp only [Formula.denseRename, Formula.vars_rename, Formula.rename_length, List.length_map]
    omega

end CNF.Chain

namespace CNF.Formula

/-- Each clause header and each literal frame contributes at least one bit. -/
theorem length_add_vars_length_le_encodedSize (f : Formula ℕ) :
    f.length + f.vars.length ≤ f.encodedSize := by
  have body : f.length + f.vars.length ≤ (f.map Clause.encodedSize).sum := by
    induction f with
    | nil => simp [vars]
    | cons c f ih =>
      have literals := List.sum_le_sum (l := c) (f := fun _ => 1)
        (g := fun l => natWireSize l.toNat) (fun l _ => natWireSize_pos l.toNat)
      simp only [List.map_const', List.sum_const_nat, Nat.mul_one] at literals
      have header := natWireSize_pos c.length
      simp only [vars, List.flatMap_cons, Clause.vars, List.length_append,
        List.length_map, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
      have cost : c.length + 1 ≤ c.encodedSize := by
        unfold Clause.encodedSize
        omega
      omega
  exact body.trans (Nat.le_add_left _ _)

/-- Charge the outer header once, and a header and three packed literals for
each exact-three row. The bound on packed codes includes the polarity bit. -/
theorem exactThree_encode_length_le (f : Formula ℕ) (rows maxVar : ℕ)
    (count : f.length ≤ rows) (width : f.ExactWidth 3)
    (vars : ∀ c ∈ f, ∀ l ∈ c, l.var ≤ maxVar) :
    f.encode.length ≤ natWireSize rows + rows * (5 + 3 * natWireSize (2 * maxVar + 1)) := by
  have rowBound (c : Clause ℕ) (hc : c ∈ f) :
      c.encodedSize ≤ 5 + 3 * natWireSize (2 * maxVar + 1) := by
    have frames := List.sum_le_sum (l := c) (fun l hl =>
      natWireSize_mono (show l.toNat ≤ 2 * maxVar + 1 by
        have := vars c hc l hl
        cases l <;> simp only [Literal.toNat, Literal.var] at * <;> omega))
    have header : natWireSize 3 = 5 := by decide
    simpa only [Clause.encodedSize, width c hc, header, List.map_const',
      List.sum_const_nat] using Nat.add_le_add_left frames 5
  have body := List.sum_le_sum rowBound
  rw [encode_length, encodedSize_eq]
  apply Nat.add_le_add (natWireSize_mono count)
  calc
    _ ≤ f.length * (5 + 3 * natWireSize (2 * maxVar + 1)) := by
      simpa only [List.map_const', List.sum_const_nat] using body
    _ ≤ _ := Nat.mul_le_mul_right _ count

end CNF.Formula

namespace MachineAdapters.RawCNF

/-- Direct output-bit bound for every raw input, including the five-row
malformed fallback. Here `Nat.size` counts binary digits. -/
theorem toExactThree_length_le (word : List Bool) :
    let k := max 5 (3 * word.length + 2)
    (toExactThree word).length ≤ 2 * k.size + 1 + k * (8 + 6 * (4 * k + 1).size) := by
  let f := toFormula word
  let k := max 5 (3 * word.length + 2)
  have count : f.vars.length + 3 * f.length + 2 ≤ k := by
    by_cases h : ∃ g : Formula ℕ, word = g.encode
    · obtain ⟨g, rfl⟩ := h
      simpa only [f, k, toFormula_encode, Formula.encode_length] using
        (show g.vars.length + 3 * g.length + 2 ≤ max 5 (3 * g.encodedSize + 2) by
          have := g.length_add_vars_length_le_encodedSize
          omega)
    · have malformed := toFormula_of_malformed (word := word) (fun g eq => h ⟨g, eq⟩)
      dsimp only [f]
      rw [malformed]
      exact Nat.le_max_left 5 _
  have rows : (Chain.chainThree f.denseRename).length ≤ k := by
    simpa only [Chain.chainThree_length, Formula.denseRename, Formula.vars_rename,
      List.length_map, Formula.rename_length] using count
  have size := Formula.exactThree_encode_length_le _ k (2 * k) rows
    (Chain.exactWidth_chainThree _) (fun c hc l hl =>
      (Chain.chainThree_dense_var_le f c hc l hl).trans (by omega))
  have code : 2 * (2 * k) + 1 = 4 * k + 1 := by omega
  simp only [code, natWireSize, encodeNat_length_eq_size] at size
  have rowBits : 5 + 3 * (2 * (4 * k + 1).size + 1) = 8 + 6 * (4 * k + 1).size := by omega
  rw [rowBits] at size
  exact size

end MachineAdapters.RawCNF
end LeanNPHardness
