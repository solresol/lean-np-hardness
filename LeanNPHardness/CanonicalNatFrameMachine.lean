import LeanNPHardness.CanonicalNatFrame
import LeanNPHardness.MachineRoutine

/-!
# A TM2 recognizer for a canonical natural prefix

The header pushes a mark for each leading one. The payload loop spends one
mark per bit and remembers the last bit in its label. A separator initializes
that bit to true, accepting the empty payload for zero. Exhausting the input
initializes or updates it to false. The loop always empties the count stack
and pushes one Boolean verdict above the caller's output.
-/

namespace LeanNPHardness.MachinePrimitives.CanonicalNatFrame

open BinaryNatLists Routines Turing

inductive Stack
  | input | count | output
  deriving DecidableEq, Fintype

inductive Label
  | header | payload (last : Bool)
  deriving Fintype

abbrev Alphabet (_ : Stack) := Bool

def contents (input count output : List Bool) : Stacks Alphabet
  | .input => input
  | .count => count
  | .output => output

private def enter (label : Label) : TM2.Stmt Alphabet Label (Option Bool) :=
  .load (fun _ => none) (.goto fun _ => label)

/-- Read one frame and push its verdict, preserving the output suffix. -/
def routine : Routine Alphabet where
  Λ := Label
  σ := Option Bool
  entry := .header
  init := none
  program
    | .header => .pop .input (fun _ bit => bit) <|
        .branch (fun bit => bit.getD false)
          (.push .count (fun _ => true) (enter .header))
          (.branch Option.isSome (enter (.payload true)) (enter (.payload false)))
    | .payload last => .pop .count (fun _ mark => mark) <|
        .branch Option.isSome
          (.pop .input (fun _ bit => bit) <|
            .branch (fun bit => bit.getD false)
              (enter (.payload true)) (enter (.payload false)))
          (.push .output (fun _ => last) .halt)

private abbrev step := flip Option.bind (TM2.step routine.program)

private def cfg (label : Option Label) (input : List Bool) (count : ℕ)
    (output : List Bool) : TM2.Cfg Alphabet Label (Option Bool) :=
  ⟨label, none, contents input (List.replicate count true) output⟩

private theorem header_one (input output : List Bool) (count : ℕ) :
    step (some (cfg (some .header) (true :: input) count output)) =
      some (cfg (some .header) input (count + 1) output) := by
  simp [step, flip, routine, enter, TM2.step, TM2.stepAux, cfg, contents,
    Function.update, List.replicate_succ]
  funext k; cases k <;> rfl

private theorem header_stop (tail : Option (List Bool)) (count : ℕ) (output : List Bool) :
    step (some (cfg (some .header) ((tail.map (false :: ·)).getD []) count output)) =
      some (cfg (some (.payload tail.isSome)) (tail.getD []) count output) := by
  cases tail <;>
    simp [step, flip, routine, enter, TM2.step, TM2.stepAux, cfg, contents, Function.update]
  funext k; cases k <;> rfl

private theorem header_marks (n : ℕ) (rest output : List Bool) (count : ℕ) :
    step^[n] (some (cfg (some .header) (List.replicate n true ++ rest) count output)) =
      some (cfg (some .header) rest (count + n) output) := by
  induction n generalizing count with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, Function.iterate_succ_apply,
      header_one, ih, Nat.succ_add]
    rfl

private theorem payload_done (last : Bool) (rest output : List Bool) :
    step (some (cfg (some (.payload last)) rest 0 output)) =
      some (cfg none rest 0 (last :: output)) := by
  simp [step, flip, routine, TM2.step, TM2.stepAux, cfg, contents, Function.update]
  funext k; cases k <;> rfl

private theorem payload_bit (input output : List Bool) (count : ℕ) (last : Bool) :
    step (some (cfg (some (.payload last)) input (count + 1) output)) =
      some (cfg (some (.payload (input.head?.getD false))) input.tail count output) := by
  cases input with
  | nil =>
    simp [step, flip, routine, enter, TM2.step, TM2.stepAux, cfg, contents,
      Function.update, List.replicate_succ]
    funext k; cases k <;> rfl
  | cons bit input =>
    cases bit <;>
      simp [step, flip, routine, enter, TM2.step, TM2.stepAux, cfg, contents,
        Function.update, List.replicate_succ] <;> funext k <;> cases k <;> rfl

private def verdict (last : Bool) : Option (List Bool × List Bool) → Bool
  | some (bits, _) => bits.getLastD last
  | none => false

private def remainder (parsed : Option (List Bool × List Bool)) : List Bool :=
  (parsed.map Prod.snd).getD []

private theorem payload_run (count : ℕ) (input output : List Bool) (last : Bool) :
    step^[count + 1] (some (cfg (some (.payload last)) input count output)) =
      some (cfg none (remainder (readBits count input)) 0
        (verdict last (readBits count input) :: output)) := by
  induction count generalizing input last with
  | zero => exact payload_done last input output
  | succ count ih =>
    rw [Function.iterate_succ_apply, payload_bit, ih]
    cases input with
    | nil => cases count <;> rfl
    | cons bit input =>
      cases h : readBits count input with
      | none => simp [readBits, h, remainder, verdict]
      | some p =>
        obtain ⟨bits, rest⟩ := p
        simp [readBits, h, remainder, verdict, -List.getLastD_eq_getLast?, List.getLastD_cons]

/-- Every raw input consists of leading marks followed by a separator and its
body, or ends while still in the header. -/
private theorem split_header (input : List Bool) :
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

private theorem run (n : ℕ) (tail : Option (List Bool)) (output : List Bool) :
    let input := List.replicate n true ++ (tail.map (false :: ·)).getD []
    let parsed := readBits n (tail.getD [])
    routine.Exits (contents input [] output) (2 * n + 2)
      (contents (remainder parsed) [] (verdict tail.isSome parsed :: output)) := by
  dsimp only
  refine ⟨none, ?_⟩
  change step^[2 * n + 2] (some (cfg (some .header) _ 0 _)) = some (cfg none _ 0 _)
  rw [show 2 * n + 2 = (n + 1) + (1 + n) by omega,
    Function.iterate_add_apply, Function.iterate_add_apply step 1 n, header_marks,
    Nat.zero_add, Function.iterate_one, header_stop, payload_run]

/-- On a complete frame, the verdict tests its last bit (true by default for
zero), and the exact cost is one step more than the consumed frame length. -/
theorem frame_exits (bits rest output : List Bool) :
    routine.Exits (contents (frame bits ++ rest) [] output) ((frame bits).length + 1)
      (contents rest [] (bits.getLastD true :: output)) := by
  rw [frame_length]
  simpa [frame, List.append_assoc, remainder, verdict] using
    run bits.length (some (bits ++ rest)) output

/-- A canonical natural is accepted, leaving the exact unread suffix. -/
theorem natural_exits (n : ℕ) (rest output : List Bool) :
    routine.Exits (contents (BinaryNatLists.encodeNat n ++ rest) [] output)
      (natWireSize n + 1) (contents rest [] (true :: output)) := by
  have valid := (canonicalPayload_iff (Computability.encodeNat n)).mpr (by simp)
  simpa only [BinaryNatLists.encodeNat, frame_length, natWireSize, valid] using
    frame_exits (Computability.encodeNat n) rest output

private theorem readUnary_unterminated (n : ℕ) :
    readUnary (List.replicate n true) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, readUnary, ih]

/-- On every raw bitstream the verdict agrees with the strict prefix decoder.
A complete frame leaves its exact suffix even if its last bit is invalid.
An incomplete frame exhausts the input. The exact cost includes count cleanup
and the transition that writes the verdict and halts. -/
theorem raw_exits (input output : List Bool) :
    routine.Exits (contents input [] output) (2 * (input.takeWhile id).length + 2)
      (contents ((readFrame input).map Prod.snd |>.getD []) []
        ((decodeCanonicalNatPrefix input).isSome :: output)) := by
  obtain ⟨n, tail, split, marks⟩ := split_header input
  rw [marks, split]
  have hr := run n tail output
  cases tail with
  | none =>
    cases n with
    | zero => exact hr
    | succ n =>
      simpa [readFrame, readUnary_unterminated, decodeCanonicalNatPrefix,
        remainder, verdict, readBits] using hr
  | some body =>
    cases h : readBits n body with
    | none =>
      simpa [decodeCanonicalNatPrefix, readFrame, readUnary_replicate, h,
        remainder, verdict] using hr
    | some p =>
      obtain ⟨bits, rest⟩ := p
      cases hv : bits.getLastD true <;>
        simpa [decodeCanonicalNatPrefix, readFrame, readUnary_replicate, h,
          remainder, verdict, -List.getLastD_eq_getLast?, hv] using hr

/-- The exact number of TM2 steps is linear in the original raw input length. -/
theorem steps_le (input : List Bool) :
    2 * (input.takeWhile id).length + 2 ≤ 2 * input.length + 2 := by
  have h := (List.takeWhile_prefix (p := id) (l := input)).length_le
  omega

end LeanNPHardness.MachinePrimitives.CanonicalNatFrame
