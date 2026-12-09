import LeanNPHardness.CanonicalCNFDecider

/-!
# A total adapter from raw bits to binary CNF

Copy the input to the output stack before running the syntax checker. A true
verdict exposes the saved word. On rejection, replace it with the encoding of
one empty clause. Time is measured in the length of the original raw word.
-/

namespace LeanNPHardness.MachineAdapters.RawCNF

open CNF MachinePrimitives Computability Routines Turing

/-- Strict decoding with one empty clause as the rejecting instance. -/
def toFormula (word : List Bool) : Formula ℕ :=
  (Formula.decodeCanonical word).getD [[]]

@[simp] theorem toFormula_encode (formula : Formula ℕ) : toFormula formula.encode = formula := by
  simp [toFormula, Formula.decodeCanonical_eq_some_iff.mpr (rfl : formula.encode = formula.encode)]

theorem toFormula_of_malformed {word : List Bool} (h : ∀ f : Formula ℕ, word ≠ f.encode) :
    toFormula word = [[]] := by
  simp [toFormula, Formula.decodeCanonical_eq_none_iff.mpr h]

theorem not_satisfiable_of_malformed {word : List Bool} (h : ∀ f : Formula ℕ, word ≠ f.encode) :
    ¬ (toFormula word).Satisfiable := by
  rw [toFormula_of_malformed h]
  exact Formula.not_satisfiable_of_nil_mem _ (by simp)

/-- A raw word yields a satisfiable formula exactly when it encodes one. -/
theorem satisfiable_iff (word : List Bool) :
    (toFormula word).Satisfiable ↔ ∃ f : Formula ℕ, word = f.encode ∧ f.Satisfiable := by
  constructor
  · intro sat
    cases h : Formula.decodeCanonical word with
    | none => exact (not_satisfiable_of_malformed (Formula.decodeCanonical_eq_none_iff.mp h) sat).elim
    | some f => exact ⟨f, Formula.decodeCanonical_eq_some_iff.mp h, by simpa [toFormula, h] using sat⟩
  · rintro ⟨f, rfl, sat⟩
    simpa using sat

/-- Relate the typed result to the two possible output words of the machine. -/
theorem encode_toFormula (word : List Bool) :
    (toFormula word).encode =
      if CanonicalCNF.accepts word then word else Formula.encode [[]] := by
  by_cases h : CanonicalCNF.accepts word = true
  · obtain ⟨f, rfl⟩ := (CanonicalCNF.accepts_iff word).mp h
    simp [h]
  · have malformed : ∀ f : Formula ℕ, word ≠ f.encode :=
      fun f eq => h ((CanonicalCNF.accepts_iff word).mpr ⟨f, eq⟩)
    simp [h, toFormula_of_malformed malformed]

private abbrev Alphabet := CanonicalCNF.Alphabet
private abbrev input : CountFits.Stack ⊕ Unit := .inl (.inr .input)
private abbrev output : CountFits.Stack ⊕ Unit := .inl (.inr .output)
private abbrev scratch : CountFits.Stack ⊕ Unit := .inr ()
private instance : Fintype binaryPredComputer.K := binaryPredComputer.kFin
private instance : Fintype (Alphabet input) := inferInstanceAs (Fintype Bool)
private instance : Fintype (Alphabet scratch) := inferInstanceAs (Fintype Bool)
private instance : Fintype (Alphabet output) := inferInstanceAs (Fintype Bool)
private instance : DecidableEq (Alphabet output) := inferInstanceAs (DecidableEq Bool)

private theorem contents_input (word out : List Bool) :
    CanonicalRowBody.contents word 0 out input = word := rfl

private theorem contents_output (word out : List Bool) :
    CanonicalRowBody.contents word 0 out output = out := rfl

private def saveWord : Routine Alphabet := copyAll input output scratch id id id false false false

private theorem saveWord_exits (word : List Bool) :
    saveWord.Exits (CanonicalRowBody.contents word 0 []) (4 * word.length + 2)
      (CanonicalRowBody.contents word 0 word) := by
  have run := copyAll_exits (Γ := Alphabet) input output scratch id id id false false false
    (by decide) (by decide) (by decide) (fun _ => rfl) (CanonicalRowBody.contents word 0 []) rfl
  simpa only [saveWord, contents_input, contents_output, Function.id_comp, List.map_id, List.append_nil,
    CanonicalRowBody.set_out] using run

private def selectWord (ok : Bool) : Routine Alphabet :=
  if ok then skip else seq (drain output) (pushList output (Formula.encode [[]]))

private theorem selectWord_exits (word : List Bool) (ok : Bool) :
    (dispatch output selectWord).ExitsLE (CanonicalRowBody.contents [] 0 (ok :: word))
      (2 * word.length + 3)
      (CanonicalRowBody.contents [] 0 (if ok then word else Formula.encode [[]])) := by
  apply dispatch_exitsLE (Γ := Alphabet) output selectWord _ ok word rfl
  rw [CanonicalRowBody.set_out]
  cases ok with
  | true => exact (skip_exits _).le.mono (by omega)
  | false =>
    have erase := drain_exits (Γ := Alphabet) output (CanonicalRowBody.contents [] 0 word)
    have emit := pushList_exits (Γ := Alphabet) output (Formula.encode [[]])
      (CanonicalRowBody.contents [] 0 [])
    rw [contents_output, CanonicalRowBody.set_out] at erase
    rw [contents_output, List.append_nil, CanonicalRowBody.set_out] at emit
    exact (seq_exits _ _ erase emit).le

def routine : Routine Alphabet :=
  seq saveWord (seq CanonicalCNF.standaloneRoutine (dispatch output selectWord))

def computer : FinTM2 := toMachine routine input output

/-- The length of the original raw bit list controls all copying, checking and cleanup. -/
noncomputable def timePolynomial : Polynomial ℕ :=
  Polynomial.X * (Polynomial.X * (11 * Polynomial.X + 48) + 61) + 31

/-- Canonical halt with exactly the typed formula's encoding and empty workspace. -/
noncomputable def outputsInTime (word : List Bool) :
    TM2OutputsInTime computer word (some (toFormula word).encode) (timePolynomial.eval word.length) := by
  apply toMachine_outputsInTime_le routine input output
  have initial : (initList computer word).stk = CanonicalRowBody.contents word 0 [] := by
    funext k
    rcases k with (k | k) | ⟨⟩ <;> first | rfl | (cases k <;> rfl)
  have final (out : List Bool) : (haltList computer out).stk = CanonicalRowBody.contents [] 0 out := by
    funext k
    rcases k with (k | k) | ⟨⟩ <;> first | rfl | (cases k <;> rfl)
  change routine.ExitsLE (initList computer word).stk _ (haltList computer _).stk
  rw [initial, final, encode_toFormula]
  apply (seq_exitsLE _ _ (saveWord_exits word).le (seq_exitsLE _ _
    (CanonicalCNF.standalone_exits word word) (selectWord_exits word (CanonicalCNF.accepts word)))).mono
  simp only [timePolynomial, CanonicalCNF.timePolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  exact le_of_eq (by ring)

/-- Total polynomial-time raw-to-typed re-encoding under the binary CNF encoding. -/
noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime RawBoolList.finEncoding Formula.finEncoding toFormula where
  tm := computer
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := timePolynomial
  outputsFun word := by
    simpa [RawBoolList.finEncoding, Formula.finEncoding, Equiv.refl] using outputsInTime word

end LeanNPHardness.MachineAdapters.RawCNF
