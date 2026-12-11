import LeanNPHardness.RawCNFReductions
import LeanNPHardness.DenseFormulaRenameMachine
import LeanNPHardness.BinaryConvertMachine

/-!
# From raw binary SAT to raw binary exact 3-SAT

Strict decoding, dense renaming and the unary chain splitter determine the
output on every word. The running time includes conversion back to binary.
The normalizer either preserves the input bits or emits a four-bit fallback.
-/

namespace LeanNPHardness.MachineAdapters.RawCNF

open CNF Computability Turing MachinePrimitives MachineComposition

/-- The canonical exact-three word emitted for an arbitrary input word. -/
def toExactThree (word : List Bool) : List Bool :=
  (Chain.chainThree (toFormula word).denseRename).encode

theorem toExactThree_encode (f : Formula ℕ) :
    toExactThree f.encode = (Chain.chainThree f.denseRename).encode := by
  rw [toExactThree, toFormula_encode]

/-- Every malformed word maps to the same encoded unsatisfiable chain. -/
theorem toExactThree_of_malformed {word : List Bool} (h : ∀ f : Formula ℕ, word ≠ f.encode) :
    toExactThree word = (Chain.chainThree [[]]).encode := by
  simp only [toExactThree, toFormula_of_malformed h]
  rfl

/-- Even no-instances produce a canonical encoding with exactly three entries per clause. -/
theorem toExactThree_spec (word : List Bool) :
    let f := Chain.chainThree (toFormula word).denseRename
    Formula.decodeCanonical (toExactThree word) = some f ∧ f.ExactWidth 3 :=
  ⟨Formula.decodeCanonical_eq_some_iff.mpr rfl, Chain.exactWidth_chainThree _⟩

/-- Correctness of the word map, independently of its running time. -/
theorem toExactThree_correct (word : List Bool) :
    rawSAT.accepts word ↔ rawExactThreeSAT.accepts (toExactThree word) :=
  (satToTyped.correct word).trans ((DenseFormulaRename.satReduction.correct _).trans
    ((ChainMachine.reduction.correct _).trans (exactThreeToRaw.correct _)))

/-- The first intermediate word has at most four more bits than the supplied input. -/
theorem normalized_length_le (word : List Bool) :
    (toFormula word).encode.length ≤ word.length + 4 := by
  rw [encode_toFormula]
  split
  · omega
  · change 4 ≤ word.length + 4
    omega

/-- The typed part builds its own dictionary, splits the renamed unary formula,
converts all clauses back to binary and returns their canonical bits. -/
noncomputable def typedToExactThreeWordComputableInPolyTime :
    TM2ComputableInPolyTime Formula.finEncoding RawBoolList.finEncoding
      (fun f => (Chain.chainThree f.denseRename).encode) :=
  let split := compositionComputableInPolyTime _ _ _ _ _
    DenseFormulaRename.computableInPolyTime ChainMachine.computableInPolyTime
  let emit := compositionComputableInPolyTime _ _ _ _ _
    BinaryConvert.computableInPolyTime encodeComputableInPolyTime
  compositionComputableInPolyTime Formula.finEncoding Unary.finEncoding RawBoolList.finEncoding
    (Chain.chainThree ∘ Formula.denseRename) Formula.encode split emit

/-- The typed part runs on at most `N + 4` bits. The outer machine also
charges the cubic normalization and the transfer of those bits. -/
noncomputable def toExactThreeTimePolynomial : Polynomial ℕ :=
  let size : Polynomial ℕ := Polynomial.X + 4
  typedToExactThreeWordComputableInPolyTime.time.comp size + 4 * size + 4 + timePolynomial

/-- Sequential TM2 with Boolean input and output alphabets. -/
noncomputable def toExactThreeMachine : TM2ComputableAux Bool Bool :=
  compositionAux computableInPolyTime.toTM2ComputableAux
    typedToExactThreeWordComputableInPolyTime.toTM2ComputableAux

/-- Canonical halt of the composed finite TM2, timed in original input bits. -/
noncomputable def toExactThreeOutputsInTime (word : List Bool) :
    TM2OutputsInTime toExactThreeMachine.tm word (some (toExactThree word))
      (toExactThreeTimePolynomial.eval word.length) := by
  let typed := typedToExactThreeWordComputableInPolyTime
  have second := typed.outputsFun (toFormula word)
  change TM2OutputsInTime typed.tm ((toFormula word).encode.map id)
    (some ((toExactThree word).map id)) (typed.time.eval (toFormula word).encode.length) at second
  simp only [List.map_id] at second
  have run := compositionMachine_outputsInTime computableInPolyTime.toTM2ComputableAux
    typed.toTM2ComputableAux word (toFormula word).encode (toExactThree word) _ _
    (outputsInTime word) (by
      change TM2OutputsInTime typed.tm ((toFormula word).encode.map id) _ _
      simpa only [List.map_id] using second)
  apply evalsToInTimeMono run
  have size := normalized_length_le word
  have time : typed.time.eval (toFormula word).encode.length ≤ typed.time.eval (word.length + 4) :=
    MachineRuntime.polynomial_eval_mono typed.time size
  have transfer := Nat.mul_le_mul_left 4 size
  simpa only [toExactThreeTimePolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_ofNat, Nat.add_assoc] using
    Nat.add_le_add time (Nat.add_le_add_right (Nat.add_le_add_right transfer 4)
      (timePolynomial.eval word.length))

/-- A polynomial-time word-to-word machine, including the malformed case. -/
noncomputable def toExactThreeComputableInPolyTime :
    TM2ComputableInPolyTime RawBoolList.finEncoding RawBoolList.finEncoding toExactThree where
  toTM2ComputableAux := toExactThreeMachine
  time := toExactThreeTimePolynomial
  outputsFun word := by
    change TM2OutputsInTime toExactThreeMachine.tm (word.map id) (some ((toExactThree word).map id))
      (toExactThreeTimePolynomial.eval word.length)
    simp only [List.map_id]
    exact toExactThreeOutputsInTime word

/-- The direct polynomial many-one reduction between the two raw languages. -/
noncomputable def satToExactThree : rawSAT.PolytimeReducesTo rawExactThreeSAT where
  map := toExactThree
  correct := toExactThree_correct
  polytime := ⟨toExactThreeComputableInPolyTime⟩

end LeanNPHardness.MachineAdapters.RawCNF
