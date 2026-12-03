import LeanNPHardness.CanonicalNatFrame
import LeanNPHardness.CountHeaderMachine

/-!
# Retaining a validated binary count header

The four-stack loader records whether the input is nonempty, then runs the
existing binary payload loader. Its most-significant-first result has a
leading zero whenever a positive-length payload was truncated. Testing the
top bit therefore detects truncation as well as noncanonical high zeros.
Only the empty payload needs the initial presence bit to distinguish zero
from a missing header. Rejection drains the tentative payload.
-/

namespace LeanNPHardness.MachinePrimitives.CanonicalCountHeader

open BinaryNatLists FrameMove Routines Turing

private def probe : Routine Alphabet where
  Λ := Unit
  σ := Bool
  entry := ()
  init := false
  program _ := .peek .input (fun _ bit => bit.isSome) (.push .output id .halt)

private theorem probe_exits (input output : List Bool) :
    probe.Exits (contents input [] [] output) 1
      (contents input [] [] (input.head?.isSome :: output)) := by
  refine ⟨input.head?.isSome, ?_⟩
  simp [probe, TM2.step, TM2.stepAux, flip, contents]
  funext k; cases k <;> rfl

private def reject : TM2.Stmt Alphabet Bool (Option Bool) :=
  .load (fun _ => none) (.goto fun _ => true)

private def emit (b : Bool) : TM2.Stmt Alphabet Bool (Option Bool) :=
  .push .output (fun _ => b) (.load (fun _ => none) .halt)

private def finish : Routine Alphabet where
  Λ := Bool
  σ := Option Bool
  entry := false
  init := none
  program
    | false => .pop .output (fun _ b => b) <|
        .branch (fun b => b.getD false)
          (.peek .work (fun _ b => b) <| .branch (fun b => b.getD true) (emit true) reject)
          reject
    | true => .pop .work (fun _ b => b) <| .branch Option.isSome reject (emit false)

private abbrev step := flip Option.bind (TM2.step finish.program)

private def cfg (label : Option Bool) (input work output : List Bool) :
    TM2.Cfg Alphabet Bool (Option Bool) :=
  ⟨label, none, contents input [] work output⟩

private theorem clear_run (input work output : List Bool) :
    step^[work.length + 1] (some (cfg (some true) input work output)) =
      some (cfg none input [] (false :: output)) := by
  induction work with
  | nil =>
    simp [step, flip, finish, emit, cfg, contents, TM2.step, TM2.stepAux, Function.update]
    funext k; cases k <;> rfl
  | cons b work ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    apply Eq.trans _ ih
    congr 1
    simp [step, flip, finish, reject, cfg, contents, TM2.step, TM2.stepAux]
    funext k; cases k <;> rfl

private theorem finish_exits (present : Bool) (input work output : List Bool) :
    let ok := present && work.head?.getD true
    finish.Exits (contents input [] work (present :: output))
      (if ok then 1 else work.length + 2)
      (contents input [] (if ok then work else []) (ok :: output)) := by
  dsimp only
  refine ⟨none, ?_⟩
  change step^[_] (some (cfg (some false) input work (present :: output))) = some (cfg none _ _ _)
  cases h : present && work.head?.getD true with
  | true =>
    simp only [↓reduceIte, Function.iterate_one]
    obtain ⟨rfl, hw⟩ := Bool.and_eq_true_iff.mp h
    simp [step, flip, finish, emit, cfg, contents, TM2.step, TM2.stepAux, Function.update, hw]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Function.iterate_succ_apply step (work.length + 1)]
    apply Eq.trans _ (clear_run input work output)
    congr 1
    cases present <;>
      simp_all [step, flip, finish, reject, cfg, contents, TM2.step, TM2.stepAux, Function.update]
      <;> funext k <;> cases k <;> rfl

/-- Leave valid digits on the work stack, most significant first, and push one verdict. -/
def routine : Routine Alphabet := seq (seq probe CountHeader.readBits) finish

private theorem loaded_exits (input rest work output : List Bool) (n : ℕ)
    (load : CountHeader.readBits.Exits (contents input [] [] (input.head?.isSome :: output)) n
      (contents rest [] work (input.head?.isSome :: output))) :
    let ok := input.head?.isSome && work.head?.getD true
    routine.Exits (contents input [] [] output)
      (1 + n + (if ok then 1 else work.length + 2))
      (contents rest [] (if ok then work else []) (ok :: output)) :=
  seq_exits _ _ (seq_exits _ _ (probe_exits input output) load)
    (finish_exits input.head?.isSome rest work output)

/-- Valid frames retain their exact payload in reverse order. An invalid high
zero costs an additional pass over the rejected payload. -/
theorem frame_exits (bits rest output : List Bool) :
    let ok := bits.getLastD true
    routine.Exits (contents (frame bits ++ rest) [] [] output)
      (2 * bits.length + 3 + (if ok then 1 else bits.length + 2))
      (contents rest [] (if ok then bits.reverse else []) (ok :: output)) := by
  have h := loaded_exits _ _ _ output _ (CountHeader.readBits_exits bits rest [] _)
  have present : (frame bits ++ rest).head?.isSome = true := by
    cases bits <;> simp [frame, List.replicate_succ]
  have high : bits.reverse.head?.getD true = bits.getLastD true := by
    simp [List.getLastD_eq_getLast?]
  simpa only [List.append_nil, present, Bool.true_and, high, List.length_reverse,
    show 1 + (2 * bits.length + 2) = 2 * bits.length + 3 by omega] using h

/-- A canonical header returns the original binary count and body in exactly
two transitions per payload bit plus four. -/
theorem natural_exits (n : ℕ) (rest output : List Bool) :
    routine.Exits (contents (BinaryNatLists.encodeNat n ++ rest) [] [] output)
      (2 * (Computability.encodeNat n).length + 4)
      (contents rest [] (Computability.encodeNat n).reverse (true :: output)) := by
  have high := (canonicalPayload_iff (Computability.encodeNat n)).mpr (by simp)
  simpa only [BinaryNatLists.encodeNat, high, ↓reduceIte] using
    frame_exits (Computability.encodeNat n) rest output

private theorem short_exits (n : ℕ) (tail : Option (List Bool)) (output : List Bool)
    (short : (tail.getD []).length < n) :
    routine.Exits
      (contents (List.replicate n true ++ (tail.map (false :: ·)).getD []) [] [] output)
      (3 * n + 5) (contents [] [] [] (false :: output)) := by
  let body := tail.getD []
  have h := loaded_exits _ _ _ output _ (CountHeader.readBits_prefix_exits n tail [] _)
  let saved := List.replicate (n - body.length) false ++ (body.take n).reverse
  change body.length < n at short
  have high : saved.head? = some false := by
    have missing : n - body.length = (n - body.length - 1) + 1 := by omega
    unfold saved
    rw [missing, List.replicate_succ]
    rfl
  have size : saved.length = n := by simp [saved]
  have dropAll : body.drop n = [] := List.drop_eq_nil_of_le (by omega)
  dsimp only [saved, body] at high size dropAll
  simpa only [List.append_nil, high, Option.getD_some, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, size, dropAll, show 1 + (2 * n + 2) + (n + 2) = 3 * n + 5 by omega] using h

private theorem readBits_short {n : ℕ} {body : List Bool} (h : body.length < n) :
    BinaryNatLists.readBits n body = none := by
  induction n generalizing body with
  | zero => omega
  | succ n ih =>
    cases body with
    | nil => rfl
    | cons b body => simp [BinaryNatLists.readBits, ih (by simpa using h)]

/-- On every raw bitstream the verdict agrees with strict decoding. Success
retains the decoded natural's binary digits, most significant first. Rejection
leaves the payload stack empty. A complete frame leaves its exact suffix and
an incomplete frame exhausts the input. The time includes rejection cleanup. -/
theorem raw_exits (input output : List Bool) :
    let h := (input.takeWhile id).length
    let parsed := decodeCanonicalNatPrefix input
    routine.Exits (contents input [] [] output)
      (2 * h + 3 + (if parsed.isSome then 1 else h + 2))
      (contents ((readFrame input).map Prod.snd |>.getD []) []
        ((parsed.map fun p => (Computability.encodeNat p.1).reverse).getD [])
        (parsed.isSome :: output)) := by
  dsimp only
  obtain ⟨n, tail, split, hn⟩ := split_frame_header input
  rw [hn, split]
  cases tail with
  | none =>
    cases n with
    | zero =>
      exact loaded_exits [] [] [] output 2 (CountHeader.readBits_prefix_exits 0 none [] _)
    | succ n =>
      simpa [readFrame, readUnary_unterminated, decodeCanonicalNatPrefix,
        show 2 * (n + 1) + 3 + (n + 1 + 2) = 3 * (n + 1) + 5 by omega] using
        short_exits (n + 1) none output (by simp)
  | some body =>
    simp only [Option.map_some, Option.getD_some]
    by_cases enough : n ≤ body.length
    · let bits := body.take n
      let rest := body.drop n
      have len : bits.length = n := by simp [bits, Nat.min_eq_left enough]
      have wire : List.replicate n true ++ false :: body = frame bits ++ rest := by
        simp [frame, len, List.append_assoc, bits, rest]
      simp only [wire]
      have read : readFrame (frame bits ++ rest) = some (bits, rest) := readFrame_eq_some_iff.mpr rfl
      cases high : bits.getLastD true with
      | false =>
        simpa [decodeCanonicalNatPrefix, read, len, -List.getLastD_eq_getLast?, high] using
          frame_exits bits rest output
      | true =>
        simpa [decodeCanonicalNatPrefix, read, len, -List.getLastD_eq_getLast?, high,
          (canonicalPayload_iff bits).mp high] using frame_exits bits rest output
    · have short := Nat.lt_of_not_ge enough
      simpa [decodeCanonicalNatPrefix, readFrame, readBits_short short,
        show 2 * n + 3 + (n + 2) = 3 * n + 5 by omega] using
        short_exits n (some body) output short

/-- Both exits take at most three steps per leading one plus five, bounded
in particular by three steps per original input bit plus five. -/
theorem steps_le (input : List Bool) :
    let h := (input.takeWhile id).length
    2 * h + 3 + (if (decodeCanonicalNatPrefix input).isSome then 1 else h + 2) ≤
      3 * input.length + 5 := by
  have := (List.takeWhile_prefix (p := id) (l := input)).length_le
  dsimp only
  split <;> omega

end LeanNPHardness.MachinePrimitives.CanonicalCountHeader
