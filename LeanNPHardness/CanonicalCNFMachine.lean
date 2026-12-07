import LeanNPHardness.CanonicalCNF
import LeanNPHardness.CanonicalRowBodyMachine

/-!
# Finite TM2 recognition of canonical binary CNF

The outer header guard checks the binary count against the unread body before
Horner expansion. Its accumulator is the row checker's independent eighth
stack. A final peek at the input distinguishes a complete formula from a
valid prefix followed by extra bits.
-/

namespace LeanNPHardness.MachinePrimitives.CanonicalCNF

open BinaryNatLists Routines Turing

abbrev Alphabet := CanonicalRowBody.Alphabet
private abbrev Extra := fun (_ : Unit) => Bool
private abbrev input : CountFits.Stack ⊕ Unit := .inl (.inr .input)
private abbrev output : CountFits.Stack ⊕ Unit := .inl (.inr .output)
private instance : Fintype (Alphabet output) := inferInstanceAs (Fintype Bool)
private instance : DecidableEq (Alphabet output) := inferInstanceAs (DecidableEq Bool)

private def working (body digits : List Bool) (n : ℕ) (out : List Bool) : Stacks Alphabet :=
  extendedStacks Extra (CountFits.contents body digits out) (fun _ => CountHeader.marks n)

private theorem set_output (body digits : List Bool) (n : ℕ) (out newOut : List Bool) :
    Function.update (working body digits n out) output newOut = working body digits n newOut := by
  funext k
  rcases k with (k | k) | u
  · cases k <;> rfl
  · cases k <;> rfl
  · cases u; rfl

private theorem working_output (body digits : List Bool) (n : ℕ) (out : List Bool) :
    working body digits n out output = out := rfl

private theorem working_input (body digits : List Bool) (n : ℕ) (out : List Bool) :
    working body digits n out input = body := rfl

private def index : CountHeader.Stack → CountFits.Stack ⊕ Unit
  | .inl k => .inl (.inr k)
  | .inr u => .inr u

private def wiring : StackMap CountHeader.Alphabet Alphabet where
  index := index
  symbol k := by rcases k with k | ⟨⟩ <;> exact Equiv.refl _

private def place (S : Stacks CountHeader.Alphabet) : Stacks Alphabet
  | .inl (.inl _) => []
  | .inl (.inr k) => S (.inl k)
  | .inr u => S (.inr u)

private def expand : Routine Alphabet :=
  wiring.routine (loop CountHeader.bitsStack (dispatch CountHeader.bitsStack CountHeader.horn))

private theorem expand_exits (n : ℕ) (body out : List Bool) :
    expand.ExitsLE (working body (Computability.encodeNat n).reverse 0 out)
      ((Computability.encodeNat n).length * (5 * n + 6) + 1) (working body [] n out) := by
  let digits := (Computability.encodeNat n).reverse
  have h := CountHeader.hornLoop_exits digits (CountHeader.contents body [] digits out [])
    0 rfl rfl rfl
  simp only [digits, SatVerify.hornerB_reverse, SatVerify.hval_encodeNat, List.length_reverse] at h
  obtain ⟨t, bound, run⟩ := h
  have lift := wiring.exits place (fun S k => ?_) (fun S k w => ?_) _ run
  · refine ⟨t, bound, ?_⟩
    convert lift using 1 <;> first | rfl | (funext k; rcases k with (k | k) | u)
    all_goals first | rfl | (cases k <;> rfl)
  · rcases k with k | ⟨⟩ <;> exact (List.map_id _).symm
  · rcases k with k | ⟨⟩ <;> try cases k
    all_goals funext j; rcases j with (j | j) | ⟨⟩ <;> try cases j
    all_goals simp [place, wiring, index, Function.update]
    all_goals exact (List.map_id _).symm

/-- On rejection, return the unread tail left by the first failing stage. -/
def inspect (word : List Bool) : Bool × List Bool :=
  match decodeBoundedCountPrefix word with
  | none => (false, ((readFrame word).map Prod.snd).getD [])
  | some (n, body) => CanonicalRowBody.inspect n body

theorem inspect_eq_decode (word rest : List Bool) :
    inspect word = (true, rest) ↔ ∃ rows, decodeCanonicalListsPrefix word = some (rows, rest) := by
  rw [decodeCanonicalListsPrefix, decodeCountedPrefix_eq_bounded]
  cases h : decodeBoundedCountPrefix word with
  | none => simp [inspect, h]
  | some p =>
    obtain ⟨n, body⟩ := p
    simpa only [inspect, h, Option.bind_some] using CanonicalRowBody.inspect_eq_decode n body rest

private def afterCount (ok : Bool) : Routine Alphabet :=
  if ok then seq expand CanonicalRowBody.routine else pushList output [false]

/-- Recognize the prefix and leave its suffix available to a caller. -/
def prefixRoutine : Routine Alphabet := seq (extend Extra CountFits.routine) (dispatch output afterCount)

/-- Cubic bound in the length of the entire raw input, including header failures. -/
def prefixBound (N : ℕ) : ℕ := N * (N * (11 * N + 48) + 53) + 24

/-- Starting with empty workspace, consume a canonical nested-list prefix or
return a false verdict. The caller's output suffix survives every exit. -/
theorem prefix_exits (word out : List Bool) :
    prefixRoutine.ExitsLE (CanonicalRowBody.contents word 0 out) (prefixBound word.length)
      (CanonicalRowBody.contents (inspect word).2 0 ((inspect word).1 :: out)) := by
  obtain ⟨t, ht, headerRun⟩ := CountFits.raw_exits word out
  have lifted := extend_exits Extra _ (fun _ => CountHeader.marks 0) headerRun
  change (extend Extra CountFits.routine).Exits (working word [] 0 out) t
    (working _ _ 0 (_ :: out)) at lifted
  cases h : decodeBoundedCountPrefix word with
  | none =>
    simp only [h, Option.map_none, Option.getD_none, Option.isSome_none] at lifted
    let tail := ((readFrame word).map Prod.snd).getD []
    have push : (afterCount false).Exits (working tail [] 0 out) 1
        (working tail [] 0 (false :: out)) := by
      change (pushList (Γ := Alphabet) output [false]).Exits _ 1 _
      simpa only [set_output, working_output, List.singleton_append] using pushList_exits (Γ := Alphabet) output [false] (working tail [] 0 out)
    rw [← set_output tail [] 0 (false :: out) out] at push
    have run := seq_exits _ _ lifted (dispatch_exits (Γ := Alphabet) output afterCount
      (working tail [] 0 (false :: out)) false out rfl push)
    simp only [prefixRoutine, inspect, h]
    refine ⟨_, ?_, run⟩
    · unfold CountFits.timeBound at ht
      unfold prefixBound
      nlinarith only [ht, Nat.zero_le (word.length ^ 3), Nat.zero_le (word.length ^ 2),
        Nat.zero_le word.length]
  | some p =>
    obtain ⟨n, body⟩ := p
    obtain ⟨wire, fits⟩ := decodeBoundedCountPrefix_eq_some_iff.mp h
    have framed := readFrame_eq_some_iff.mpr wire
    simp only [h, framed, Option.map_some, Option.getD_some, Option.isSome_some] at lifted
    have call := seq_exitsLE _ _ (expand_exits n body out) (CanonicalRowBody.bounded_exits n body out fits)
    change (afterCount true).ExitsLE (working body (Computability.encodeNat n).reverse 0 out) _ _ at call
    rw [← set_output body (Computability.encodeNat n).reverse 0 (true :: out) out] at call
    have run := seq_exitsLE _ _ lifted.le (dispatch_exitsLE (Γ := Alphabet) output afterCount
      (working body (Computability.encodeNat n).reverse 0 (true :: out)) true out rfl call)
    have size : body.length ≤ word.length := by simp [wire]
    have digits := (encodeNat_length_le n).trans (fits.trans size)
    have expandCost := Nat.mul_le_mul digits (show 5 * n + 6 ≤ 5 * word.length + 6 by omega)
    have rowCost := Nat.mul_le_mul size (show body.length * (11 * body.length + 37) + 25 ≤
        word.length * (11 * word.length + 37) + 25 from
      Nat.add_le_add_right (Nat.mul_le_mul size (by omega)) _)
    simp only [prefixRoutine, inspect, h]
    apply run.mono
    unfold prefixBound
    unfold CountFits.timeBound at ht
    nlinarith only [ht, expandCost, rowCost]

/-- Require exhaustion after the last clause. -/
def accepts (word : List Bool) : Bool :=
  let (ok, rest) := inspect word
  ok && rest.isEmpty

/-- The accepted language is the image of the binary formula encoder. -/
theorem accepts_iff (word : List Bool) :
    accepts word = true ↔ ∃ formula : CNF.Formula ℕ, word = formula.encode := by
  have empty : accepts word = true ↔ inspect word = (true, []) := by
    unfold accepts
    cases inspect word with | mk ok tail => cases ok <;> cases tail <;> simp
  rw [empty, inspect_eq_decode]
  constructor
  · rintro ⟨rows, parsed⟩
    exact ⟨CNF.Formula.ofNatLists rows, by
      simpa [CNF.Formula.encode] using decodeCanonicalListsPrefix_eq_some_iff.mp parsed⟩
  · rintro ⟨formula, rfl⟩
    exact ⟨formula.toNatLists, decodeCanonicalListsPrefix_eq_some_iff.mpr (List.append_nil _).symm⟩

private def finish : Routine Alphabet where
  Λ := Unit
  σ := Bool
  entry := ()
  init := false
  program _ := .pop output (fun _ b => b.getD false)
    (.peek input (fun ok b => ok && b.isNone) (.push output id .halt))

private theorem finish_exits (word out : List Bool) (ok : Bool) :
    finish.Exits (working word [] 0 (ok :: out)) 1
      (working word [] 0 ((ok && word.isEmpty) :: out)) := by
  refine ⟨ok && word.isEmpty, ?_⟩
  simp only [Function.iterate_one, flip, Option.bind_some, finish, TM2.step, TM2.stepAux,
    set_output, working_output, working_input, List.head?_cons, Option.getD_some,
    List.tail_cons, id_eq]
  cases word <;> rfl

/-- Check a complete binary CNF word, rejecting any trailing bit. -/
def routine : Routine Alphabet := seq prefixRoutine finish

/-- The finite TM2 returns the exact complete-word verdict in at most one step
beyond the prefix bound, preserving the unread tail and clearing all six work stacks. -/
theorem raw_exits (word out : List Bool) :
    routine.ExitsLE (CanonicalRowBody.contents word 0 out) (prefixBound word.length + 1)
      (CanonicalRowBody.contents (inspect word).2 0 (accepts word :: out)) := by
  exact seq_exitsLE _ _ (prefix_exits word out)
    (finish_exits (inspect word).2 out (inspect word).1).le

end LeanNPHardness.MachinePrimitives.CanonicalCNF
