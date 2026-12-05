import LeanNPHardness.CountedNatEntriesMachine
import LeanNPHardness.CountFitsMachine

/-!
# Recognizing a counted list of canonical natural frames

The raw count check retains digits only when their numeric value fits the
unread body. Its success branch expands the digits into marks and validates
one entry per mark. An oversized header never enters the expansion routine.
-/

namespace LeanNPHardness.MachinePrimitives.CanonicalNatList

open BinaryNatLists Routines

private abbrev output : CountFits.Stack := .inr .output

private def index : CountHeader.Stack → CountFits.Stack
  | .inl k => .inr k
  | .inr () => .inl .input

private def wiring : StackMap CountHeader.Alphabet CountFits.Alphabet where
  index := index
  symbol k := by rcases k with k | ⟨⟩ <;> exact Equiv.refl _

private def place (S : Stacks CountHeader.Alphabet) : Stacks CountFits.Alphabet
  | .inr k => S (.inl k)
  | .inl .input => S (.inr ())
  | .inl .work | .inl .output => []

private theorem place_contents (body digits out : List Bool) :
    place (CountHeader.contents body [] digits out []) = CountFits.contents body digits out := by
  funext k; rcases k with k | k <;> cases k <;> rfl

private def afterCount (ok : Bool) : Routine CountFits.Alphabet :=
  if ok then wiring.routine CountedNatEntries.fromDigits else pushList output [false]

private theorem entries_exits (n : ℕ) (body out : List Bool) (fits : n ≤ body.length) :
    (afterCount true).ExitsLE (CountFits.contents body (Computability.encodeNat n).reverse out)
      (body.length * (5 * body.length + 15) + 5)
      (CountFits.contents (CountedNatEntries.inspect n body).2 []
        ((CountedNatEntries.inspect n body).1 :: out)) := by
  obtain ⟨steps, bound, run⟩ := CountedNatEntries.fromDigits_exits n body out fits
  have lift := wiring.exits place (fun S k => ?_) (fun S k w => ?_) CountedNatEntries.fromDigits run
  · exact ⟨steps, bound, by simpa only [afterCount, ite_true, CountedNatEntries.contents, CountHeader.marks,
        List.replicate_zero, place_contents] using lift⟩
  · rcases k with k | ⟨⟩ <;> exact (List.map_id _).symm
  · rcases k with k | k <;> cases k <;> funext j <;> rcases j with j | j <;> cases j <;>
      simp [place, wiring, index, Function.update]
    all_goals exact (List.map_id _).symm

/-- The returned suffix starts after the header on header rejection, and after
the last inspected entry once its count has passed the guard. -/
def inspect (word : List Bool) : Bool × List Bool :=
  match decodeBoundedCountPrefix word with
  | none => (false, ((readFrame word).map Prod.snd).getD [])
  | some (n, body) => CountedNatEntries.inspect n body

/-- Exact agreement with the strict list decoder, including the successful suffix. -/
theorem inspect_eq_decode (word rest : List Bool) :
    inspect word = (true, rest) ↔ ∃ xs, decodeCanonicalNatListPrefix word = some (xs, rest) := by
  rw [decodeCanonicalNatListPrefix_eq_bounded]
  cases h : decodeBoundedCountPrefix word with
  | none => simp [inspect, h]
  | some p =>
    obtain ⟨n, body⟩ := p
    simpa only [inspect, h, Option.bind_some] using CountedNatEntries.inspect_eq_decode n body rest

/-- Run the bounded header, dispatch on its verdict, and return one verdict bit. -/
def routine : Routine CountFits.Alphabet := seq CountFits.routine (dispatch output afterCount)

/-- A uniform bound in the complete raw input size, including both rejection paths. -/
def timeBound (N : ℕ) : ℕ := N * (11 * N + 37) + 22

theorem steps_le {B N : ℕ} (h : B ≤ N) :
    CountFits.timeBound N + (B * (5 * B + 15) + 5 + 1) ≤ timeBound N := by
  have bound := Nat.mul_le_mul h (show 5 * B + 15 ≤ 5 * N + 15 by omega)
  unfold CountFits.timeBound timeBound
  nlinarith only [bound]

/-- On all raw inputs, the machine preserves the unread suffix and caller
output, clears every work stack and writes its verdict within the bit bound. -/
theorem raw_exits (word out : List Bool) :
    routine.ExitsLE (CountFits.contents word [] out) (timeBound word.length)
      (CountFits.contents (inspect word).2 [] ((inspect word).1 :: out)) := by
  have guardRun := CountFits.raw_exits word out
  dsimp only at guardRun
  have pop (body digits : List Bool) (ok : Bool) :
      Function.update (CountFits.contents body digits (ok :: out)) output out =
        CountFits.contents body digits out := by
    funext k; rcases k with k | k <;> cases k <;> rfl
  cases h : decodeBoundedCountPrefix word with
  | none =>
    simp only [h, Option.map_none, Option.getD_none, Option.isSome_none] at guardRun
    let tail := ((readFrame word).map Prod.snd).getD []
    have push : (afterCount false).Exits (CountFits.contents tail [] out) 1
        (CountFits.contents tail [] (false :: out)) := by
      change (pushList (Γ := CountFits.Alphabet) output [false]).Exits _ 1 _
      convert pushList_exits (Γ := CountFits.Alphabet) output [false] _ using 1
      funext k; rcases k with k | k <;> cases k <;> rfl
    rw [← pop tail [] false] at push
    have run := seq_exitsLE _ _ guardRun (dispatch_exitsLE output afterCount _ false out rfl push.le)
    have bound := steps_le (B := 0) (Nat.zero_le word.length)
    simpa only [routine, inspect, h] using run.mono (m := timeBound word.length) (by omega)
  | some p =>
    obtain ⟨n, body⟩ := p
    obtain ⟨wire, fits⟩ := decodeBoundedCountPrefix_eq_some_iff.mp h
    have frame := readFrame_eq_some_iff.mpr wire
    simp only [h, frame, Option.map_some, Option.getD_some, Option.isSome_some] at guardRun
    have check := entries_exits n body out fits
    rw [← pop body (Computability.encodeNat n).reverse true] at check
    have run := seq_exitsLE _ _ guardRun (dispatch_exitsLE output afterCount _ true out rfl check)
    have len : body.length ≤ word.length := by simp [wire]
    simpa only [routine, inspect, h] using run.mono (steps_le len)

end LeanNPHardness.MachinePrimitives.CanonicalNatList
