import LeanNPHardness.BinaryNatLists

/-!
# Canonical natural frames on raw bit streams

A frame contains a unary length, a separator and exactly that many payload bits.
In the little-endian natural encoding the empty payload represents zero, and
a positive number ends in a true bit. The strict prefix decoder checks both
the frame boundary and this final bit before returning the untouched suffix.
-/

namespace LeanNPHardness.BinaryNatLists

open Computability

/-- Every raw input consists of leading marks followed by a separator and its
body, or ends while still in the header. -/
theorem split_frame_header (input : List Bool) :
    ∃ (n : ℕ) (tail : Option (List Bool)),
      input = List.replicate n true ++ (tail.map (false :: ·)).getD [] ∧
      (input.takeWhile id).length = n := by
  induction input with
  | nil => exact ⟨0, none, rfl, rfl⟩
  | cons bit input ih =>
    cases bit with
    | false => exact ⟨0, some input, rfl, rfl⟩
    | true =>
      obtain ⟨n, tail, h, hn⟩ := ih
      exact ⟨n + 1, tail, by rw [List.replicate_succ, List.cons_append, h],
        by simp [hn]⟩

theorem readUnary_unterminated (n : ℕ) :
    readUnary (List.replicate n true) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, readUnary, ih]

/-- Read one complete frame, with no restriction on its payload. -/
def readFrame (input : List Bool) : Option (List Bool × List Bool) := do
  let (count, payload) ← readUnary input
  readBits count payload

private theorem readUnary_sound {input rest : List Bool} {count : ℕ}
    (h : readUnary input = some (count, rest)) :
    input = List.replicate count true ++ false :: rest := by
  induction input generalizing count rest with
  | nil => simp [readUnary] at h
  | cons bit input ih =>
    cases bit with
    | false =>
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      rfl
    | true =>
      obtain ⟨⟨n, tail⟩, hn, he⟩ := Option.bind_eq_some_iff.mp h
      change some (n + 1, tail) = some (count, rest) at he
      cases he
      rw [ih hn, List.replicate_succ]
      rfl

private theorem readBits_sound {count : ℕ} {input bits rest : List Bool}
    (h : readBits count input = some (bits, rest)) :
    count = bits.length ∧ input = bits ++ rest := by
  induction count generalizing input bits rest with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    exact ⟨rfl, rfl⟩
  | succ count ih =>
    cases input with
    | nil => simp [readBits] at h
    | cons bit input =>
      obtain ⟨⟨bs, tail⟩, hb, he⟩ := Option.bind_eq_some_iff.mp h
      change some (bit :: bs, tail) = some (bits, rest) at he
      cases he
      obtain ⟨rfl, rfl⟩ := ih hb
      exact ⟨rfl, rfl⟩

theorem readFrame_eq_some_iff {input bits rest : List Bool} :
    readFrame input = some (bits, rest) ↔ input = frame bits ++ rest := by
  constructor
  · intro h
    obtain ⟨⟨count, payload⟩, header, body⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := readBits_sound body
    simpa [frame, List.append_assoc] using readUnary_sound header
  · rintro rfl
    simp [readFrame, frame, List.append_assoc]

private theorem getLast?_encodePosNum (p : PosNum) :
    (encodePosNum p).getLast? = some true := by
  induction p <;> simp_all [encodePosNum, List.getLast?_cons]

private theorem encode_decodePosNum_append_true (lowBits : List Bool) :
    encodePosNum (decodePosNum (lowBits ++ [true])) = lowBits ++ [true] := by
  induction lowBits with
  | nil => rfl
  | cons bit lowBits ih => cases bit <;> simp [decodePosNum, encodePosNum, ih]

/-- The last-bit check accepts precisely the payloads reproduced by the encoder. -/
theorem canonicalPayload_iff (bits : List Bool) :
    bits.getLastD true = true ↔ Computability.encodeNat (decodeNat bits) = bits := by
  constructor
  · intro accepted
    cases last : bits.getLast? with
    | none =>
      obtain rfl := List.getLast?_eq_none_iff.mp last
      rfl
    | some bit =>
      have : bit = true := by simpa [List.getLastD_eq_getLast?, last] using accepted
      subst bit
      obtain ⟨lowBits, rfl⟩ := List.getLast?_eq_some_iff.mp last
      simp [Computability.encodeNat, decodeNat, decodeNum, PosNum.cast_to_num,
        encodeNum, encode_decodePosNum_append_true]
  · intro h
    rw [← h]
    unfold Computability.encodeNat
    cases (decodeNat bits : Num) <;> simp [encodeNum, getLast?_encodePosNum]

/-- Decode a natural only when its complete canonical frame is present. -/
def decodeCanonicalNatPrefix (input : List Bool) : Option (ℕ × List Bool) := do
  let (bits, rest) ← readFrame input
  if bits.getLastD true then some (decodeNat bits, rest) else none

/-- Exact success contract on arbitrary input, including the unread suffix. -/
theorem decodeCanonicalNatPrefix_eq_some_iff {input rest : List Bool} {n : ℕ} :
    decodeCanonicalNatPrefix input = some (n, rest) ↔ input = encodeNat n ++ rest := by
  constructor
  · intro h
    obtain ⟨⟨bits, tail⟩, frameRead, result⟩ := Option.bind_eq_some_iff.mp h
    change (if bits.getLastD true then some (decodeNat bits, tail) else none) =
      some (n, rest) at result
    split at result
    · rename_i accepted
      cases result
      simpa [encodeNat, (canonicalPayload_iff bits).mp accepted] using
        readFrame_eq_some_iff.mp frameRead
    · contradiction
  · rintro rfl
    have valid := (canonicalPayload_iff (Computability.encodeNat n)).mpr (by simp)
    simp [decodeCanonicalNatPrefix, encodeNat,
      readFrame_eq_some_iff.mpr rfl, -List.getLastD_eq_getLast?, valid]

theorem decodeCanonicalNatPrefix_eq_none_iff {input : List Bool} :
    decodeCanonicalNatPrefix input = none ↔ ∀ n rest, input ≠ encodeNat n ++ rest := by
  simp only [Option.eq_none_iff_forall_ne_some, Prod.forall, ne_eq,
    decodeCanonicalNatPrefix_eq_some_iff]

/-- A successful parse makes strict progress, even when the natural is zero. -/
theorem decodeCanonicalNatPrefix_rest_length_lt {input rest : List Bool} {n : ℕ}
    (h : decodeCanonicalNatPrefix input = some (n, rest)) : rest.length < input.length := by
  rw [decodeCanonicalNatPrefix_eq_some_iff.mp h, List.length_append, encodeNat_length]
  exact Nat.lt_add_of_pos_left (natWireSize_pos n)

end LeanNPHardness.BinaryNatLists
