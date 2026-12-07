import LeanNPHardness.CanonicalNatFrame

/-!
# Strict decoding of a counted list on raw bits

The header and each entry must be canonical. A list body can contain at most
one entry per bit, so an oversized count is rejected before the entry loop.
-/

namespace LeanNPHardness.BinaryNatLists

variable {α : Type*}

/-- Read exactly the requested entries, collecting them in reverse order. -/
private def readEntries (read : List Bool → Option (α × List Bool)) :
    ℕ → List Bool → List α → Option (List α × List Bool)
  | 0, input, acc => some (acc.reverse, input)
  | n + 1, input, acc => do
    let (x, tail) ← read input
    readEntries read n tail (x :: acc)

/-- Probe only as far as the requested count, leaving a longer caller suffix unexamined. -/
private def countFits (input : List Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => input[n]?.isSome

private theorem countFits_iff {input : List Bool} {count : ℕ} :
    countFits input count = true ↔ count ≤ input.length := by
  cases count <;> simp [countFits, Nat.succ_le_iff]

/-- Read a canonical count and ensure the unread body has at least one bit per entry. -/
def decodeBoundedCountPrefix (input : List Bool) : Option (ℕ × List Bool) :=
  (decodeCanonicalNatPrefix input).filter (fun p => countFits p.2 p.1)

theorem decodeBoundedCountPrefix_eq_some_iff {input body : List Bool} {n : ℕ} :
    decodeBoundedCountPrefix input = some (n, body) ↔
      input = encodeNat n ++ body ∧ n ≤ body.length := by
  simp [decodeBoundedCountPrefix, decodeCanonicalNatPrefix_eq_some_iff, countFits_iff]

/-- Decode a body with a known entry count. Each encoded entry must occupy at
least one bit for the length check to accept every canonical body. -/
def decodeCountedBody (read : List Bool → Option (α × List Bool))
    (count : ℕ) (input : List Bool) : Option (List α × List Bool) :=
  if countFits input count then readEntries read count input [] else none

theorem decodeCountedBody_of_length_lt (read : List Bool → Option (α × List Bool))
    {count : ℕ} {input : List Bool} (h : input.length < count) :
    decodeCountedBody read count input = none := by
  simp [decodeCountedBody, countFits_iff, Nat.not_le_of_lt h]

section
variable {read : List Bool → Option (α × List Bool)} {encode : α → List Bool}
  (spec : ∀ {input x rest}, read input = some (x, rest) ↔ input = encode x ++ rest)

include spec

private theorem readEntries_sound {count : ℕ} {input rest : List Bool} {acc values : List α}
    (h : readEntries read count input acc = some (values, rest)) :
    ∃ xs, xs.length = count ∧ input = xs.flatMap encode ++ rest ∧ values = acc.reverse ++ xs := by
  induction count generalizing input acc with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    exact ⟨[], rfl, rfl, (List.append_nil _).symm⟩
  | succ count ih =>
    obtain ⟨⟨x, tail⟩, hx, htail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs, rfl, rfl, rfl⟩ := ih htail
    exact ⟨x :: xs, rfl, by simpa [List.append_assoc] using spec.mp hx,
      by simp [List.reverse_cons, List.append_assoc]⟩

private theorem readEntries_encode (xs acc : List α) (rest : List Bool) :
    readEntries read xs.length (xs.flatMap encode ++ rest) acc =
      some (acc.reverse ++ xs, rest) := by
  induction xs generalizing acc with
  | nil => simp [readEntries]
  | cons x xs ih =>
    simp [readEntries, List.append_assoc, spec.mpr rfl, ih, List.reverse_cons]

/-- An exact count and a concatenation of canonical entries characterize success,
including the case of zero entries above an arbitrary suffix. -/
theorem decodeCountedBody_eq_some_iff (positive : ∀ x, 0 < (encode x).length)
    {count : ℕ} {input rest : List Bool} {xs : List α} :
    decodeCountedBody read count input = some (xs, rest) ↔
      xs.length = count ∧ input = xs.flatMap encode ++ rest := by
  constructor
  · intro h
    unfold decodeCountedBody at h
    split at h
    · obtain ⟨ys, hlen, hinput, rfl⟩ := readEntries_sound spec h
      exact ⟨hlen, hinput⟩
    · contradiction
  · rintro ⟨rfl, rfl⟩
    have fits : xs.length ≤ (xs.flatMap encode ++ rest).length := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons, List.flatMap_cons, List.length_append] at *
        have := positive x
        omega
    rw [decodeCountedBody, ite_eq_left (countFits_iff.mpr fits)]
    simpa only [List.reverse_nil, List.nil_append] using readEntries_encode spec xs [] rest

end

/-- Read a canonical length header, then that many entries with the supplied reader. -/
def decodeCountedPrefix (read : List Bool → Option (α × List Bool))
    (input : List Bool) : Option (List α × List Bool) :=
  match decodeCanonicalNatPrefix input with
  | some (count, body) => decodeCountedBody read count body
  | none => none

/-- Factoring out the bounded header preserves any counted prefix reader. -/
theorem decodeCountedPrefix_eq_bounded (read : List Bool → Option (α × List Bool))
    (word : List Bool) :
    decodeCountedPrefix read word =
      (decodeBoundedCountPrefix word).bind fun p =>
        decodeCountedBody read p.1 p.2 := by
  unfold decodeCountedPrefix decodeBoundedCountPrefix
  cases decodeCanonicalNatPrefix word with
  | none => rfl
  | some p =>
    cases h : countFits p.2 p.1 <;> simp [Option.filter, decodeCountedBody, h]

/-- A counted prefix consists of a canonical count and the entries in source order. -/
theorem decodeCountedPrefix_eq_some_iff {read : List Bool → Option (α × List Bool)}
    {encodeEntry : α → List Bool}
    (spec : ∀ {input x rest}, read input = some (x, rest) ↔ input = encodeEntry x ++ rest)
    (positive : ∀ x, 0 < (encodeEntry x).length)
    {input rest : List Bool} {xs : List α} :
    decodeCountedPrefix read input = some (xs, rest) ↔
      input = (encodeNat xs.length ++ xs.flatMap encodeEntry) ++ rest := by
  have bodySpec := @decodeCountedBody_eq_some_iff α read encodeEntry spec positive
  constructor
  · intro h
    unfold decodeCountedPrefix at h
    split at h
    next count body header =>
      obtain ⟨rfl, rfl⟩ := bodySpec.mp h
      simpa only [List.append_assoc] using decodeCanonicalNatPrefix_eq_some_iff.mp header
    next => contradiction
  · rintro rfl
    unfold decodeCountedPrefix
    rw [List.append_assoc]
    simp [decodeCanonicalNatPrefix_eq_some_iff.mpr rfl, bodySpec.mpr ⟨rfl, rfl⟩]

/-- Read a canonical length header and exactly that many canonical natural frames. -/
def decodeCanonicalNatListPrefix (input : List Bool) : Option (List ℕ × List Bool) :=
  decodeCountedPrefix decodeCanonicalNatPrefix input

/-- Factoring out the bounded header gives the same strict list decoder. -/
theorem decodeCanonicalNatListPrefix_eq_bounded (word : List Bool) :
    decodeCanonicalNatListPrefix word =
      (decodeBoundedCountPrefix word).bind fun p =>
        decodeCountedBody decodeCanonicalNatPrefix p.1 p.2 :=
  decodeCountedPrefix_eq_bounded _ _

theorem decodeCanonicalNatListPrefix_eq_some_iff {input rest : List Bool} {xs : List ℕ} :
    decodeCanonicalNatListPrefix input = some (xs, rest) ↔ input = encodeNatList xs ++ rest :=
  decodeCountedPrefix_eq_some_iff (fun {_ _ _} => decodeCanonicalNatPrefix_eq_some_iff)
    (fun n => by simpa using natWireSize_pos n)

theorem decodeCanonicalNatListPrefix_eq_none_iff {input : List Bool} :
    decodeCanonicalNatListPrefix input = none ↔ ∀ xs rest, input ≠ encodeNatList xs ++ rest := by
  simp only [Option.eq_none_iff_forall_ne_some, Prod.forall, ne_eq,
    decodeCanonicalNatListPrefix_eq_some_iff]

/-- Even an empty list consumes a count header. -/
theorem decodeCanonicalNatListPrefix_rest_length_lt {input rest : List Bool} {xs : List ℕ}
    (h : decodeCanonicalNatListPrefix input = some (xs, rest)) : rest.length < input.length := by
  rw [decodeCanonicalNatListPrefix_eq_some_iff.mp h, encodeNatList]
  simp only [List.length_append, encodeNat_length]
  have := natWireSize_pos xs.length
  omega

end LeanNPHardness.BinaryNatLists
