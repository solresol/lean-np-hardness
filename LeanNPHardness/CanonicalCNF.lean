import LeanNPHardness.CanonicalNatList
import LeanNPHardness.CNFEncoding

/-!
# Recognizing canonical binary CNF on arbitrary bits

The nested-list reader returns the unread suffix. At the formula boundary the
suffix must be empty, and each packed natural yields one literal by parity.
-/

namespace LeanNPHardness

namespace BinaryNatLists

/-- Read one nested list, including the count header of each empty row. -/
def decodeCanonicalListsPrefix (bits : List Bool) : Option (List (List ℕ) × List Bool) :=
  decodeCountedPrefix decodeCanonicalNatListPrefix bits

theorem decodeCanonicalListsPrefix_eq_some_iff {bits rest : List Bool} {rows : List (List ℕ)} :
    decodeCanonicalListsPrefix bits = some (rows, rest) ↔ bits = encode rows ++ rest :=
  decodeCountedPrefix_eq_some_iff (fun {_ _ _} => decodeCanonicalNatListPrefix_eq_some_iff)
    (fun xs => by
      rw [encodeNatList_length]
      exact (natWireSize_pos xs.length).trans_le (Nat.le_add_right _ _))

end BinaryNatLists

namespace CNF

/-- Both parity cases reproduce the original packed natural, including zero. -/
@[simp] theorem Literal.toNat_ofNat (code : ℕ) : (Literal.ofNat code).toNat = code := by
  unfold Literal.ofNat
  split <;> simp only [Literal.toNat] <;> omega

@[simp] theorem Formula.toNatLists_ofNatLists (rows : List (List ℕ)) :
    (ofNatLists rows).toNatLists = rows := by
  simp [toNatLists, ofNatLists, List.map_map, Function.comp_def]

namespace Formula

/-- Decode an entire canonical binary CNF word, requiring exhaustion after its last clause. -/
def decodeCanonical (bits : List Bool) : Option (Formula ℕ) := do
  let (rows, []) ← BinaryNatLists.decodeCanonicalListsPrefix bits | none
  return ofNatLists rows

/-- Success identifies the exact input bits and every literal and clause occurrence. -/
theorem decodeCanonical_eq_some_iff {bits : List Bool} {formula : Formula ℕ} :
    decodeCanonical bits = some formula ↔ bits = formula.encode := by
  constructor
  · intro h
    obtain ⟨⟨rows, rest⟩, parsed, result⟩ := Option.bind_eq_some_iff.mp h
    cases rest with
    | nil =>
      obtain rfl := Option.some.inj result
      simpa [encode] using BinaryNatLists.decodeCanonicalListsPrefix_eq_some_iff.mp parsed
    | cons bit rest => contradiction
  · rintro rfl
    have parsed : BinaryNatLists.decodeCanonicalListsPrefix formula.encode =
        some (formula.toNatLists, []) :=
      BinaryNatLists.decodeCanonicalListsPrefix_eq_some_iff.mpr (List.append_nil _).symm
    simp [decodeCanonical, parsed]

theorem decodeCanonical_eq_none_iff {bits : List Bool} :
    decodeCanonical bits = none ↔ ∀ formula : Formula ℕ, bits ≠ formula.encode := by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, decodeCanonical_eq_some_iff]

end Formula

end CNF

end LeanNPHardness
