import LeanNPHardness.CanonicalCNFMachine
import LeanNPHardness.ComplexityClasses

/-!
# Deciding canonical binary CNF on arbitrary bit strings

The parser leaves the first unexamined suffix on its input stack. Even a
rejected header or literal leaves a suffix of the original word, so draining
it after recording the verdict adds at most two steps per original bit plus one.
-/

namespace LeanNPHardness.MachinePrimitives.CanonicalCNF

open BinaryNatLists Computability Routines Turing

private theorem frame_suffix (word : List Bool) :
    ((readFrame word).map Prod.snd |>.getD []) <:+ word := by
  cases h : readFrame word with
  | none => simp
  | some p =>
    obtain ⟨bits, tail⟩ := p
    exact ⟨frame bits, (readFrame_eq_some_iff.mp h).symm⟩

private theorem entries_suffix (n : ℕ) (word : List Bool) :
    (CountedNatEntries.inspect n word).2 <:+ word := by
  induction n generalizing word with
  | zero => exact List.suffix_rfl
  | succ n ih =>
    rw [CountedNatEntries.inspect]
    cases h : decodeCanonicalNatPrefix word with
    | none => exact frame_suffix word
    | some p =>
      obtain ⟨k, tail⟩ := p
      exact (ih tail).trans
        ⟨BinaryNatLists.encodeNat k, (decodeCanonicalNatPrefix_eq_some_iff.mp h).symm⟩

/-- The same bounded header guards both the outer row count and each row's entry count. -/
private theorem header_suffix (inspectBody : ℕ → List Bool → Bool × List Bool)
    (bodySuffix : ∀ n body, (inspectBody n body).2 <:+ body) (word : List Bool) :
    (match decodeBoundedCountPrefix word with
     | none => (false, ((readFrame word).map Prod.snd).getD [])
     | some (n, body) => inspectBody n body).2 <:+ word := by
  cases h : decodeBoundedCountPrefix word with
  | none => exact frame_suffix word
  | some p =>
    obtain ⟨n, body⟩ := p
    exact (bodySuffix n body).trans
      ⟨BinaryNatLists.encodeNat n, (decodeBoundedCountPrefix_eq_some_iff.mp h).1.symm⟩

private theorem rows_suffix (n : ℕ) (word : List Bool) :
    (CanonicalRowBody.inspect n word).2 <:+ word := by
  induction n generalizing word with
  | zero => exact List.suffix_rfl
  | succ n ih =>
    have row : (CanonicalNatList.inspect word).2 <:+ word :=
      header_suffix CountedNatEntries.inspect entries_suffix word
    rw [CanonicalRowBody.inspect]
    cases h : CanonicalNatList.inspect word with
    | mk ok tail =>
      rw [h] at row
      cases ok with
      | false => exact row
      | true => exact (ih tail).trans row

/-- Both verdicts leave a suffix of the original word, including on failure inside a row. -/
theorem inspect_suffix (word : List Bool) : (inspect word).2 <:+ word :=
  header_suffix CanonicalRowBody.inspect rows_suffix word

private abbrev inputStack : CountFits.Stack ⊕ Unit := .inl (.inr .input)
private abbrev outputStack : CountFits.Stack ⊕ Unit := .inl (.inr .output)
private instance : Fintype binaryPredComputer.K := binaryPredComputer.kFin
private instance : Fintype (Alphabet inputStack) := inferInstanceAs (Fintype Bool)

/-- Discard the unread suffix while retaining the already computed verdict and caller output. -/
theorem cleanup_exits (tail out : List Bool) :
    (drain (Γ := Alphabet) inputStack).Exits (CanonicalRowBody.contents tail 0 out)
      (2 * tail.length + 1) (CanonicalRowBody.contents [] 0 out) := by
  convert drain_exits (Γ := Alphabet) inputStack (CanonicalRowBody.contents tail 0 out) using 1 <;> try rfl
  funext k
  rcases k with (k | k) | ⟨⟩ <;> first | rfl | (cases k <;> rfl)

def standaloneRoutine : Routine Alphabet := seq routine (drain inputStack)

def computer : FinTM2 := toMachine standaloneRoutine inputStack outputStack

/-- Cubic in the length of the original raw word, including the final drain. -/
noncomputable def timePolynomial : Polynomial ℕ :=
  Polynomial.X * (Polynomial.X * (11 * Polynomial.X + 48) + 55) + 26

/-- The standalone checker also preserves any bits already below the verdict on output. -/
theorem standalone_exits (word out : List Bool) :
    standaloneRoutine.ExitsLE (CanonicalRowBody.contents word 0 out)
      (timePolynomial.eval word.length) (CanonicalRowBody.contents [] 0 (accepts word :: out)) := by
  apply (seq_exitsLE _ _ (raw_exits word out)
    (cleanup_exits (inspect word).2 (accepts word :: out)).le).mono
  simp only [prefixBound, timePolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  nlinarith only [(inspect_suffix word).length_le]

/-- The standalone TM2 halts with reset control, one verdict bit, and all other stacks empty. -/
noncomputable def outputsInTime (word : List Bool) :
    TM2OutputsInTime computer word (some [accepts word]) (timePolynomial.eval word.length) := by
  apply toMachine_outputsInTime_le standaloneRoutine inputStack outputStack
  have initial : (initList computer word).stk = CanonicalRowBody.contents word 0 [] := by
    funext k
    rcases k with (k | k) | ⟨⟩ <;> first | rfl | (cases k <;> rfl)
  have final (out : List Bool) : (haltList computer out).stk = CanonicalRowBody.contents [] 0 out := by
    funext k
    rcases k with (k | k) | ⟨⟩ <;> first | rfl | (cases k <;> rfl)
  change standaloneRoutine.ExitsLE (initList computer word).stk _ (haltList computer _).stk
  rw [initial, final]
  exact standalone_exits word []

/-- A total polynomial-time Boolean checker on the identity encoding of raw bits. -/
noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime RawBoolList.finEncoding finEncodingBoolBool accepts where
  tm := computer
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := timePolynomial
  outputsFun word := by
    simpa [RawBoolList.finEncoding, finEncodingBoolBool, encodeBool, Equiv.refl] using
      outputsInTime word

/-- The raw words that encode some binary CNF formula, irrespective of satisfiability. -/
def language : EncodedLanguage (List Bool) where
  encoding := RawBoolList.finEncoding
  accepts word := ∃ formula : CNF.Formula ℕ, word = formula.encode

theorem language_inP : language.InP :=
  ⟨EncodedLanguage.PolytimeDecider.ofAcceptsIff accepts accepts_iff ⟨computableInPolyTime⟩⟩

end LeanNPHardness.MachinePrimitives.CanonicalCNF
