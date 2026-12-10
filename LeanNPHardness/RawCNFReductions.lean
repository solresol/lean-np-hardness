import LeanNPHardness.RawCNFAdapter
import LeanNPHardness.SatVerifyMachine
import LeanNPHardness.VerifierTransport

/-!
# SAT and exact 3-SAT on raw binary words

A raw yes-instance is the canonical encoding of a typed yes-instance. Strict
normalization supplies the reduction to typed formulas on every bit string.
The converse uses the identity machine on the bits already encoding the formula.
-/

namespace LeanNPHardness.MachineAdapters.RawCNF

open CNF MachinePrimitives

/-- Canonical words whose CNF formula belongs to the given language. -/
def wordLanguage (language : Language (Formula Nat)) : EncodedLanguage (List Bool) where
  encoding := RawBoolList.finEncoding
  accepts word := ∃ f : Formula Nat, word = f.encode ∧ language f

/-- Passing to raw bits preserves membership on every typed formula. -/
theorem accepts_encode_iff (language : Language (Formula Nat)) (f : Formula Nat) :
    (wordLanguage language).accepts f.encode ↔ language f := by
  constructor
  · rintro ⟨g, eq, hg⟩
    exact Formula.encode_injective eq ▸ hg
  · intro hf
    exact ⟨f, rfl, hf⟩

abbrev rawSAT := wordLanguage SAT
abbrev rawExactKSAT (k : Nat) := wordLanguage (ExactKSAT k)
abbrev rawExactThreeSAT := rawExactKSAT 3

/-- A typed exact-width yes-instance produced by normalization has a canonical
source word, since the malformed fallback contains an empty clause. -/
theorem exactKSAT_toFormula_iff (k : Nat) (word : List Bool) :
    ExactKSAT k (toFormula word) ↔ (rawExactKSAT k).accepts word := by
  constructor
  · intro h
    obtain ⟨f, rfl, _⟩ := (satisfiable_iff word).mp h.2.2
    exact ⟨f, rfl, by simpa only [toFormula_encode] using h⟩
  · rintro ⟨f, rfl, hf⟩
    simpa only [toFormula_encode] using hf

/-- Typed input already occupies the raw output stack of the one-step identity machine. -/
noncomputable def encodeComputableInPolyTime :
    TM2ComputableInPolyTime Formula.finEncoding RawBoolList.finEncoding Formula.encode where
  tm := Turing.idComputer Bool
  inputAlphabet := Equiv.cast rfl
  outputAlphabet := Equiv.cast rfl
  time := 1
  outputsFun f := (Turing.idComputableInPolyTime Formula.encode).outputsFun f

/-- Normalize every raw SAT instance, including malformed words. -/
noncomputable def satToTyped : rawSAT.PolytimeReducesTo encodedSAT where
  map := toFormula
  correct word := (satisfiable_iff word).symm
  polytime := ⟨computableInPolyTime⟩

/-- Emit the canonical encoding of the typed SAT instance. -/
noncomputable def satToRaw : encodedSAT.PolytimeReducesTo rawSAT where
  map := Formula.encode
  correct f := (accepts_encode_iff SAT f).symm
  polytime := ⟨encodeComputableInPolyTime⟩

/-- The same normalizer works for every fixed width, including zero. -/
noncomputable def exactKToTyped (k : Nat) :
    (rawExactKSAT k).PolytimeReducesTo (encodedExactKSAT k) where
  map := toFormula
  correct word := (exactKSAT_toFormula_iff k word).symm
  polytime := ⟨computableInPolyTime⟩

/-- Canonical encoding preserves the width guard and every literal occurrence. -/
noncomputable def exactKToRaw (k : Nat) :
    (encodedExactKSAT k).PolytimeReducesTo (rawExactKSAT k) where
  map := Formula.encode
  correct f := (accepts_encode_iff (ExactKSAT k) f).symm
  polytime := ⟨encodeComputableInPolyTime⟩

noncomputable def exactThreeToTyped : rawExactThreeSAT.PolytimeReducesTo encodedExactThreeSAT :=
  exactKToTyped 3

noncomputable def exactThreeToRaw : encodedExactThreeSAT.PolytimeReducesTo rawExactThreeSAT :=
  exactKToRaw 3

/-- SAT is NP-complete over all bit strings, with malformed strings rejected. -/
theorem rawSAT_NPComplete : rawSAT.NPComplete :=
  EncodedLanguage.NPComplete.of_reduction BinaryConvert.encodedSAT_NPHard satToRaw
    (EncodedLanguage.InNP.of_reduction satToTyped SatVerify.encodedSAT_inNP)

/-- The same transfer gives NP-completeness of exact 3-SAT over all bit strings. -/
theorem rawExactThreeSAT_NPComplete : rawExactThreeSAT.NPComplete :=
  EncodedLanguage.NPComplete.of_reduction BinaryConvert.encodedExactThreeSAT_NPHard exactThreeToRaw
    (EncodedLanguage.InNP.of_reduction exactThreeToTyped ExactThreeVerify.encodedExactThreeSAT_inNP)

end LeanNPHardness.MachineAdapters.RawCNF
