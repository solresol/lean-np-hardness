import LeanNPHardness.CanonicalNatFrameMachine
import LeanNPHardness.CanonicalNatList
import LeanNPHardness.CountHeaderMachine
import LeanNPHardness.MachineRoutineStackMap

/-!
# Checking the entries of a counted list on raw bits

The remaining-entry stack controls the loop independently of the payload-length
stack of the single-frame recognizer. On the first bad entry the machine keeps
that recognizer's unread suffix, drains the remaining count and returns false.
-/

namespace LeanNPHardness.MachinePrimitives.CountedNatEntries

open BinaryNatLists Routines

/-- Verdict and unread suffix, including where the first malformed frame stopped. -/
def inspect : ℕ → List Bool → Bool × List Bool
  | 0, word => (true, word)
  | n + 1, word =>
    match decodeCanonicalNatPrefix word with
    | some (_, tail) => inspect n tail
    | none => (false, ((readFrame word).map Prod.snd).getD [])

/-- Success consumes exactly the requested number of canonical entries, in order. -/
theorem inspect_eq_true_iff (n : ℕ) (word rest : List Bool) :
    inspect n word = (true, rest) ↔
      ∃ xs : List ℕ, xs.length = n ∧ word = xs.flatMap BinaryNatLists.encodeNat ++ rest := by
  induction n generalizing word with
  | zero => simp [inspect]
  | succ n ih =>
    constructor
    · intro h
      cases hd : decodeCanonicalNatPrefix word with
      | none => simp [inspect, hd] at h
      | some p =>
        obtain ⟨x, tail⟩ := p
        obtain ⟨xs, hl, hw⟩ := (ih tail).mp (by simpa [inspect, hd] using h)
        exact ⟨x :: xs, by simp [hl], by
          rw [decodeCanonicalNatPrefix_eq_some_iff.mp hd, hw]
          simp [List.append_assoc]⟩
    · rintro ⟨xs, hl, rfl⟩
      cases xs with
      | nil => simp at hl
      | cons x xs =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        simp only [List.flatMap_cons, List.append_assoc, inspect,
          decodeCanonicalNatPrefix_eq_some_iff.mpr rfl]
        exact (ih _).mpr ⟨xs, hl, rfl⟩

/-- The stack verdict agrees with the pure counted-body decoder on arbitrary words. -/
theorem inspect_eq_decode (n : ℕ) (word rest : List Bool) :
    inspect n word = (true, rest) ↔
      ∃ xs, decodeCountedBody decodeCanonicalNatPrefix n word = some (xs, rest) := by
  rw [inspect_eq_true_iff]
  apply exists_congr
  intro xs
  exact (decodeCountedBody_eq_some_iff (fun {_ _ _} => decodeCanonicalNatPrefix_eq_some_iff)
    (fun k => by simpa using natWireSize_pos k)).symm

abbrev Alphabet := CountHeader.Alphabet
private abbrev remaining := CountHeader.remaining
private abbrev output : CountHeader.Stack := .inl .output

private def frameIndex : CanonicalNatFrame.Stack → CountHeader.Stack
  | .input => .inl .input
  | .count => .inl .count
  | .output => output

private def frameMap : StackMap CanonicalNatFrame.Alphabet Alphabet where
  index := frameIndex
  symbol k := by cases k <;> exact Equiv.refl _

private def place (marks : List Bool) (S : Stacks CanonicalNatFrame.Alphabet) : Stacks Alphabet
  | .inl .input => S .input
  | .inl .count => S .count
  | .inl .work => []
  | .inl .output => S .output
  | .inr () => marks

/-- Boundary stacks for the entry loop. Both frame scratch stacks start empty. -/
def contents (word : List Bool) (n : ℕ) (out : List Bool) : Stacks Alphabet :=
  CountHeader.contents word [] [] out (CountHeader.marks n)

private theorem frame_exits (n : ℕ) (word out : List Bool) :
    (frameMap.routine CanonicalNatFrame.routine).Exits (contents word n out)
      (2 * (word.takeWhile id).length + 2)
      (contents (((readFrame word).map Prod.snd).getD []) n
        ((decodeCanonicalNatPrefix word).isSome :: out)) := by
  let put := place (CountHeader.marks n)
  have lift := frameMap.exits put (fun S k => ?_) (fun S k w => ?_)
    CanonicalNatFrame.routine (CanonicalNatFrame.raw_exits word out)
  · have hp (w o : List Bool) : put (CanonicalNatFrame.contents w [] o) = contents w n o := by
      funext k; rcases k with k | k <;> cases k <;> rfl
    simpa only [hp] using lift
  · cases k <;> exact (List.map_id _).symm
  · cases k <;> funext j <;> rcases j with j | ⟨⟩ <;> try cases j
    all_goals simp [put, place, frameIndex, frameMap, output, Function.update]
    all_goals exact (List.map_id _).symm

private def advance (ok : Bool) : Routine Alphabet :=
  seq (if ok then popOne remaining else drain remaining) (pushList output [ok])

private def entry : Routine Alphabet :=
  seq (popOne output) (seq (frameMap.routine CanonicalNatFrame.routine) (dispatch output advance))

/-- Install a success verdict for the empty list, then check frames while marks remain. -/
def routine : Routine Alphabet := seq (pushList output [true]) (loop remaining entry)

local macro "stack_eq" : tactic =>
  `(tactic| (funext k; rcases k with k | k <;> cases k <;>
            simp [contents, CountHeader.contents, CountedLiteralBody.contents,
              FrameMove.contents, output, remaining, CountHeader.remaining,
              CountedLiteralBody.remainingStack, CountHeader.marks, List.replicate_succ]))

private theorem advance_exits (ok : Bool) (n : ℕ) (tail out : List Bool) :
    (advance ok).Exits (contents tail (n + 1) out)
      (if ok then 2 else 2 * (n + 1) + 2)
      (contents tail (if ok then n else 0) (ok :: out)) := by
  cases ok with
  | false =>
    have clear : (drain (Γ := Alphabet) remaining).Exits (contents tail (n + 1) out)
        (2 * (n + 1) + 1) (contents tail 0 out) := by
      convert drain_exits (Γ := Alphabet) remaining _ using 1
      · simp [contents, CountHeader.contents, CountedLiteralBody.contents, remaining,
          CountHeader.remaining, CountedLiteralBody.remainingStack, CountHeader.marks]
      · stack_eq
    have push := pushList_exits (Γ := Alphabet) output [false] (contents tail 0 out)
    convert seq_exits _ _ clear push using 1 <;> first | rfl | stack_eq
  | true =>
    have pop : (popOne (Γ := Alphabet) remaining).Exits (contents tail (n + 1) out) 1
        (contents tail n out) := by
      convert popOne_exits (Γ := Alphabet) remaining _ using 1
      stack_eq
    have push := pushList_exits (Γ := Alphabet) output [true] (contents tail n out)
    convert seq_exits _ _ pop push using 1 <;> first | rfl | stack_eq

private theorem entry_exits (n : ℕ) (word out : List Bool) :
    let ok := (decodeCanonicalNatPrefix word).isSome
    let tail := ((readFrame word).map Prod.snd).getD []
    entry.Exits (contents word (n + 1) (true :: out))
      (1 + ((2 * (word.takeWhile id).length + 2) + ((if ok then 2 else 2 * (n + 1) + 2) + 1)))
      (contents tail (if ok then n else 0) (ok :: out)) := by
  intro ok tail
  have pop : (popOne (Γ := Alphabet) output).Exits (contents word (n + 1) (true :: out)) 1
      (contents word (n + 1) out) := by
    convert popOne_exits (Γ := Alphabet) output _ using 1
    stack_eq
  have upd : Function.update (contents tail (n + 1) (ok :: out)) output out =
      contents tail (n + 1) out := by stack_eq
  have finish := advance_exits ok n tail out
  rw [← upd] at finish
  exact seq_exits _ _ pop (seq_exits _ _ (frame_exits (n + 1) word out)
    (dispatch_exits (Γ := Alphabet) output advance (contents tail (n + 1) (ok :: out)) ok out rfl finish))

private theorem loop_exits_raw (n : ℕ) (word out : List Bool) :
    (loop remaining entry).ExitsLE (contents word n (true :: out))
      (2 * word.length + 7 * n + 3)
      (contents (inspect n word).2 0 ((inspect n word).1 :: out)) := by
  induction n generalizing word with
  | zero => exact (loop_exits_nil remaining entry _ rfl).le.mono (by omega)
  | succ n ih =>
    have nonempty : contents word (n + 1) (true :: out) remaining ≠ [] := by
      change List.replicate (n + 1) true ≠ []; simp
    have step := entry_exits n word out
    dsimp only at step
    cases h : decodeCanonicalNatPrefix word with
    | none =>
      simp only [h, Option.isSome_none, Bool.false_eq_true, ite_false] at step
      have doneRun := loop_exits_nil remaining entry
        (contents (((readFrame word).map Prod.snd).getD []) 0 (false :: out)) rfl
      have run := loop_exits_cons remaining entry nonempty step doneRun
      have headBound := CanonicalNatFrame.steps_le word
      simpa only [inspect, h] using run.le.mono (m := 2 * word.length + 7 * (n + 1) + 3) (by omega)
    | some p =>
      obtain ⟨x, tail⟩ := p
      have wire := decodeCanonicalNatPrefix_eq_some_iff.mp h
      have parsed := readFrame_eq_some_iff.mpr wire
      simp only [h, parsed, Option.isSome_some, Option.map_some, Option.getD_some,
        ite_true] at step
      have run := loop_exitsLE_cons remaining entry nonempty step.le (ih tail)
      have size : (word.takeWhile id).length = (Computability.encodeNat x).length := by
        rw [wire]
        simp [BinaryNatLists.encodeNat, frame, List.append_assoc]
      have length := congrArg List.length wire
      simp only [List.length_append, BinaryNatLists.encodeNat, frame_length] at length
      simpa only [inspect, h] using run.mono (m := 2 * word.length + 7 * (n + 1) + 3) (by omega)

/-- Check exactly the preloaded count, or stop at the first malformed frame.
The bound includes discarding the remaining counter and restoring the caller's output suffix. -/
theorem raw_exits (n : ℕ) (word out : List Bool) :
    routine.ExitsLE (contents word n out) (2 * word.length + 7 * n + 4)
      (contents (inspect n word).2 0 ((inspect n word).1 :: out)) := by
  have push : (pushList (Γ := Alphabet) output [true]).Exits (contents word n out) 1
      (contents word n (true :: out)) := by
    convert pushList_exits (Γ := Alphabet) output [true] _ using 1
    stack_eq
  exact (seq_exitsLE _ _ push.le (loop_exits_raw n word out)).mono (by omega)

/-- Expand retained most-significant-first digits into the loop's own counter. -/
def fromDigits : Routine Alphabet :=
  seq (loop CountHeader.bitsStack (dispatch CountHeader.bitsStack CountHeader.horn)) routine

/-- On the accepted count branch, Horner expansion and entry checking together
have a polynomial bound in the unread body's bit length. -/
theorem fromDigits_exits (n : ℕ) (word out : List Bool) (fits : n ≤ word.length) :
    fromDigits.ExitsLE
      (CountHeader.contents word [] (Computability.encodeNat n).reverse out [])
      (word.length * (5 * word.length + 15) + 5)
      (contents (inspect n word).2 0 ((inspect n word).1 :: out)) := by
  let digits := (Computability.encodeNat n).reverse
  have expand := CountHeader.hornLoop_exits digits (CountHeader.contents word [] digits out [])
    0 rfl rfl rfl
  simp only [digits, SatVerify.hornerB_reverse, SatVerify.hval_encodeNat, List.length_reverse] at expand
  have packed := expand.congr (T := contents word n out) (by
    funext k; rcases k with k | ⟨⟩ <;> try cases k
    all_goals simp [contents, CountHeader.contents, CountedLiteralBody.contents, FrameMove.contents,
      CountHeader.bitsStack, CountHeader.remaining, CountedLiteralBody.remainingStack])
  have run := seq_exitsLE _ _ packed (raw_exits n word out)
  have cost := Nat.mul_le_mul ((encodeNat_length_le n).trans fits)
    (show 5 * n + 6 ≤ 5 * word.length + 6 by omega)
  exact run.mono (by simp only [Nat.mul_add] at *; omega)

end LeanNPHardness.MachinePrimitives.CountedNatEntries
