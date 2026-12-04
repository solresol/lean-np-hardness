import LeanNPHardness.BinaryArithmetic
import LeanNPHardness.CanonicalCountHeaderMachine
import LeanNPHardness.CanonicalNatList
import LeanNPHardness.CertificateCountMachine
import LeanNPHardness.MachineRoutineCall
import LeanNPHardness.MachineRoutineRightExtension

/-!
# Checking a binary count against an unread body

The body supplies the loop iterations. A private binary copy of the count
undergoes one saturated decrement per body bit. Each iteration restores that
bit to the input stack. The final residual is zero exactly when the count
fits. The validated digits survive success for use by the counted parser.
-/

namespace LeanNPHardness.MachinePrimitives.CountFits

open Computability Turing Routines

abbrev Stack := PredStack ⊕ FrameMove.Stack
abbrev Alphabet := ExtendedAlphabet (Γ := binaryPredComputer.Γ) FrameMove.Alphabet

instance (k : Stack) : Fintype (Alphabet k) := by
  cases k <;> exact inferInstanceAs (Fintype Bool)

instance (k : Stack) : DecidableEq (Alphabet k) := by
  cases k <;> exact inferInstanceAs (DecidableEq Bool)

private abbrev counter : Stack := .inl .input
private abbrev scratch : Stack := .inl .work
private abbrev result : Stack := .inl .output
private abbrev input : Stack := .inr .input
private abbrev pending : Stack := .inr .count
private abbrev retained : Stack := .inr .work
private abbrev output : Stack := .inr .output

private def working (countBits scratchBits resultBits : List Bool)
    (caller : Stacks FrameMove.Alphabet) : Stacks Alphabet :=
  extendedStacks FrameMove.Alphabet
    (fun k => match k with | .input => countBits | .work => scratchBits | .output => resultBits) caller

/-- At the parser boundary only the unread body, retained digits and caller output are live. -/
def contents (body digits out : List Bool) : Stacks Alphabet :=
  working [] [] [] (FrameMove.contents body [] digits out)

local macro "stack_eq" : tactic =>
  `(tactic| (funext k; rcases k with k | k <;> cases k <;>
    simp [working, contents, FrameMove.contents, counter, scratch, result, input,
      pending, retained, output, Function.comp_def]))

private def prepareCount : Routine Alphabet :=
  seq (copyAll retained scratch result id id id false false false)
    (moveAll (Γ := Alphabet) scratch counter id false)

private theorem prepareCount_exits (bits body out : List Bool) :
    prepareCount.Exits (contents body bits.reverse out) (6 * bits.length + 3)
      (working bits [] [] (FrameMove.contents body [] bits.reverse out)) := by
  have first : (copyAll (Γ := Alphabet) retained scratch result id id id false false false).Exits
      (contents body bits.reverse out) (4 * bits.length + 2)
      (working [] bits.reverse [] (FrameMove.contents body [] bits.reverse out)) := by
    convert copyAll_exits (Γ := Alphabet) retained scratch result id id id false false false
      (by decide) (by decide) (by decide) (fun _ => rfl) (contents body bits.reverse out) rfl using 1
    · simp [contents, working, retained, FrameMove.contents]
    · stack_eq
  have second : (moveAll (Γ := Alphabet) scratch counter id false).Exits
      (working [] bits.reverse [] (FrameMove.contents body [] bits.reverse out))
      (2 * bits.length + 1) (working bits [] [] (FrameMove.contents body [] bits.reverse out)) := by
    convert moveAll_exits (Γ := Alphabet) scratch counter (by decide) id false _ using 1
    · simp [working, scratch]
    · stack_eq
  convert seq_exits _ _ first second using 1 <;> first | rfl | omega

private def decrement : Routine Alphabet :=
  seq (extend FrameMove.Alphabet (ofMachine binaryPredComputer))
    (seq (moveAll (Γ := Alphabet) result scratch id false)
      (moveAll (Γ := Alphabet) scratch counter id false))

private theorem decrement_exits (n : ℕ) (caller : Stacks FrameMove.Alphabet) :
    decrement.ExitsLE (working (encodeNat n) [] [] caller) (6 * (encodeNat n).length + 5)
      (working (encodeNat n.pred) [] [] caller) := by
  let bits := encodeNat n
  let next := encodeNat n.pred
  have pred : binaryPredBits bits = next := binaryPredBits_encodeNat n
  have size : next.length ≤ bits.length := pred ▸ binaryPredBits_length_le bits
  obtain ⟨t, bound, run⟩ := ofMachine_extended_exits FrameMove.Alphabet binaryPredComputer caller
    bits (binaryPredBits bits) _ (binaryPred_outputsInTime bits)
  rw [pred] at run
  have call : (extend FrameMove.Alphabet (ofMachine binaryPredComputer)).Exits
      (working bits [] [] caller) t (working [] [] next caller) := by
    convert run using 1 <;> funext k <;> rcases k with k | k <;> cases k <;> rfl
  have rev : (moveAll (Γ := Alphabet) result scratch id false).Exits (working [] [] next caller)
      (2 * next.length + 1) (working [] next.reverse [] caller) := by
    convert moveAll_exits (Γ := Alphabet) result scratch (by decide) id false _ using 1 <;> first | rfl | stack_eq
  have ret : (moveAll (Γ := Alphabet) scratch counter id false).Exits (working [] next.reverse [] caller)
      (2 * next.length + 1) (working next [] [] caller) := by
    convert moveAll_exits (Γ := Alphabet) scratch counter (by decide) id false _ using 1
    · simp [working, scratch]
    · stack_eq
  exact ((seq_exits _ _ call (seq_exits _ _ rev ret)).le).mono (by change _ ≤ 6 * bits.length + 5; omega)

private def tick : Routine Alphabet :=
  seq (movePop pending input id false) decrement

private theorem scan_exits (todo : List Bool) (n : ℕ) (body digits out : List Bool) :
    (loop pending tick).ExitsLE (working (encodeNat n) [] [] (FrameMove.contents body todo digits out))
      (todo.length * (6 * (encodeNat n).length + 7) + 1)
      (working (encodeNat (n - todo.length)) [] [] (FrameMove.contents (todo.reverse ++ body) [] digits out)) := by
  induction todo generalizing n body with
  | nil => simpa using (loop_exits_nil pending tick
      (working (encodeNat n) [] [] (FrameMove.contents body [] digits out)) rfl).le
  | cons b todo ih =>
    have transfer : (movePop (Γ := Alphabet) pending input id false).Exits
        (working (encodeNat n) [] [] (FrameMove.contents body (b :: todo) digits out)) 1
        (working (encodeNat n) [] [] (FrameMove.contents (b :: body) todo digits out)) := by
      convert movePop_exits (Γ := Alphabet) pending input (by decide) id false
        (working (encodeNat n) [] [] (FrameMove.contents body (b :: todo) digits out)) b todo rfl using 1
      stack_eq
    have dec := decrement_exits n (FrameMove.contents (b :: body) todo digits out)
    have run := loop_exitsLE_cons pending tick (by simp [working, pending, FrameMove.contents])
      (seq_exitsLE _ _ transfer.le dec) (ih n.pred (b :: body))
    have size : (encodeNat n.pred).length ≤ (encodeNat n).length := by
      simpa only [binaryPredBits_encodeNat] using binaryPredBits_length_le (encodeNat n)
    have costs := Nat.mul_le_mul_left todo.length (show 6 * (encodeNat n.pred).length + 7 ≤
      6 * (encodeNat n).length + 7 by omega)
    refine (run.mono ?_).congr ?_
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    · simp [List.reverse_cons, List.append_assoc, Nat.pred_eq_sub_one, Nat.sub_sub, Nat.add_comm 1 todo.length]

private def probe : Routine Alphabet where
  Λ := Unit
  σ := Bool
  entry := ()
  init := false
  program _ := .peek counter (fun _ b => b.isNone) (.push output id .halt)

private def cleanup (ok : Bool) : Routine Alphabet :=
  if ok then pushList output [true]
  else seq (drain counter) (seq (drain retained) (pushList output [false]))

private def finish : Routine Alphabet := seq probe (dispatch output cleanup)

private theorem finish_exits (residue body digits out : List Bool) :
    finish.ExitsLE (working residue [] [] (FrameMove.contents body [] digits out))
      (2 * residue.length + 2 * digits.length + 5)
      (contents body (if residue.isEmpty then digits else []) (residue.isEmpty :: out)) := by
  let S := working residue [] [] (FrameMove.contents body [] digits out)
  let marked := working residue [] [] (FrameMove.contents body [] digits (residue.isEmpty :: out))
  have test : probe.Exits S 1 marked := by
    refine ⟨residue.isEmpty, ?_⟩
    cases residue <;> simp [probe, TM2.step, TM2.stepAux, flip, S, marked, working, counter,
      output, FrameMove.contents] <;> stack_eq
  have unmark : Function.update marked output out = S := by dsimp [marked, S]; stack_eq
  suffices h : (cleanup residue.isEmpty).ExitsLE S (2 * residue.length + 2 * digits.length + 3)
      (contents body (if residue.isEmpty then digits else []) (residue.isEmpty :: out)) by
    rw [← unmark] at h
    exact (seq_exitsLE _ _ test.le (dispatch_exitsLE output cleanup marked _ out rfl h)).mono
      (m := 2 * residue.length + 2 * digits.length + 5) (by omega)
  cases residue with
  | nil =>
    have push := pushList_exits (Γ := Alphabet) output [true] S
    refine (push.le.mono (by omega)).congr ?_
    dsimp [S]; stack_eq
  | cons b bs =>
    have clear : (drain (Γ := Alphabet) counter).Exits S (2 * (b :: bs).length + 1)
        (contents body digits out) := by
      convert drain_exits (Γ := Alphabet) counter S using 1 <;> first | rfl | (dsimp [S]; stack_eq)
    have erase : (drain (Γ := Alphabet) retained).Exits (contents body digits out)
        (2 * digits.length + 1) (contents body [] out) := by
      convert drain_exits (Γ := Alphabet) retained _ using 1 <;> first | rfl | stack_eq
    have push : (pushList (Γ := Alphabet) output [false]).Exits (contents body [] out) 1
        (contents body [] (false :: out)) := by
      convert pushList_exits (Γ := Alphabet) output [false] _ using 1
      stack_eq
    exact (seq_exits _ _ clear (seq_exits _ _ erase push)).le.mono (by omega)

/-- Test the validated count. Restore all body bits on both exits and erase an oversized count. -/
def checkBody : Routine Alphabet :=
  seq prepareCount
    (seq (moveAll (Γ := Alphabet) input pending id false) (seq (loop pending tick) finish))

/-- The number of decrements is the number of actual body bits, even for an oversized count.
All digit copies, transfers, loop tests and cleanup are charged. -/
theorem checkBody_exits (n : ℕ) (body out : List Bool) :
    let d := (encodeNat n).length
    let fits := decide (n ≤ body.length)
    checkBody.ExitsLE (contents body (encodeNat n).reverse out)
      (body.length * (6 * d + 9) + 10 * d + 10)
      (contents body (if fits then (encodeNat n).reverse else []) (fits :: out)) := by
  dsimp only
  let bits := encodeNat n
  let digits := bits.reverse
  have rev : (moveAll (Γ := Alphabet) input pending id false).Exits
      (working bits [] [] (FrameMove.contents body [] digits out)) (2 * body.length + 1)
      (working bits [] [] (FrameMove.contents [] body.reverse digits out)) := by
    convert moveAll_exits (Γ := Alphabet) input pending (by decide) id false _ using 1 <;> first | rfl | stack_eq
  have scan := scan_exits body.reverse n [] digits out
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at scan
  have size : (encodeNat (n - body.length)).length ≤ bits.length := by
    simp only [bits, BinaryNatLists.encodeNat_length_eq_size]
    exact Nat.size_le_size (Nat.sub_le _ _)
  have verdict : (encodeNat (n - body.length)).isEmpty = decide (n ≤ body.length) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.isEmpty_iff, CertificateCount.encodeNat_eq_nil_iff, Nat.sub_eq_zero_iff_le]
  have last := finish_exits (encodeNat (n - body.length)) body digits out
  rw [verdict] at last
  have run := seq_exitsLE _ _ (prepareCount_exits bits body out).le
    (seq_exitsLE _ _ rev.le (seq_exitsLE _ _ scan last))
  refine run.mono ?_
  simp only [digits, List.length_reverse, bits, Nat.mul_add] at *
  omega

private def afterHeader (ok : Bool) : Routine Alphabet :=
  if ok then checkBody else pushList output [false]

/-- Strictly read the header and require that the remaining raw word can supply one bit per entry. -/
def routine : Routine Alphabet :=
  seq (extendRight binaryPredComputer.Γ CanonicalCountHeader.routine) (dispatch output afterHeader)

/-- Uniform time bound in the complete raw input length. -/
def timeBound (N : ℕ) : ℕ := N * (6 * N + 22) + 16

/-- The raw-header bound, dispatch and complete body check fit one polynomial
for a header with `d` length marks, one separator, `d` payload bits and a `B`-bit body. -/
theorem steps_le (d B N : ℕ) (h : N = 2 * d + 1 + B) :
    3 * N + 5 + (B * (6 * d + 9) + 10 * d + 10 + 1) ≤ timeBound N := by
  have prod := Nat.mul_le_mul (show B ≤ N by omega) (show 6 * d + 9 ≤ 6 * N + 9 by omega)
  simp only [timeBound, Nat.mul_add] at *
  omega

/-- A count survives exactly when the header is canonical and the count fits the body.
All work stacks clear on failure, and both exits preserve the unread suffix and caller output. -/
theorem raw_exits (word out : List Bool) :
    let accepted := BinaryNatLists.decodeBoundedCountPrefix word
    routine.ExitsLE (contents word [] out) (timeBound word.length)
      (contents (((BinaryNatLists.readFrame word).map Prod.snd).getD [])
        ((accepted.map fun p => (encodeNat p.1).reverse).getD []) (accepted.isSome :: out)) := by
  dsimp only
  have spec : BinaryNatLists.decodeBoundedCountPrefix word =
      (BinaryNatLists.decodeCanonicalNatPrefix word).filter (fun p => decide (p.1 ≤ p.2.length)) := by
    apply Option.ext
    rintro ⟨n, body⟩
    simp [BinaryNatLists.decodeBoundedCountPrefix_eq_some_iff,
      BinaryNatLists.decodeCanonicalNatPrefix_eq_some_iff]
  rw [spec]
  have loaded := extendRight_exits binaryPredComputer.Γ CanonicalCountHeader.routine
    (fun _ => []) (CanonicalCountHeader.raw_exits word out)
  have loadBound := loaded.le.mono (CanonicalCountHeader.steps_le word)
  have emptyWorking (caller : Stacks FrameMove.Alphabet) :
      extendedStacks (Γ := binaryPredComputer.Γ) FrameMove.Alphabet (fun _ => []) caller =
        working [] [] [] caller := by
    funext k; rcases k with k | k <;> cases k <;> rfl
  simp only [emptyWorking] at loadBound
  cases h : BinaryNatLists.decodeCanonicalNatPrefix word with
  | none =>
    simp only [h, Option.map_none, Option.getD_none, Option.isSome_none] at loadBound
    let rest := ((BinaryNatLists.readFrame word).map Prod.snd).getD []
    have restore : (afterHeader false).Exits
        (Function.update (contents rest [] (false :: out)) output out) 1
        (contents rest [] (false :: out)) := by
      convert pushList_exits (Γ := Alphabet) output [false] _ using 1 <;> first | rfl | stack_eq
    have run := seq_exitsLE _ _ loadBound
      (dispatch_exitsLE output afterHeader (contents rest [] (false :: out)) false out rfl restore.le)
    exact run.mono (by simp [timeBound, Nat.mul_add]; omega)
  | some p =>
    obtain ⟨n, body⟩ := p
    have wire := BinaryNatLists.decodeCanonicalNatPrefix_eq_some_iff.mp h
    have frame : BinaryNatLists.readFrame word = some (encodeNat n, body) :=
      BinaryNatLists.readFrame_eq_some_iff.mpr wire
    simp only [h, frame, Option.map_some, Option.getD_some, Option.isSome_some] at loadBound ⊢
    let digits := (encodeNat n).reverse
    have unmark : Function.update (contents body digits (true :: out)) output out =
        contents body digits out := by stack_eq
    have check := checkBody_exits n body out
    dsimp only at check
    rw [← unmark] at check
    have run := seq_exitsLE _ _ loadBound
      (dispatch_exitsLE output afterHeader (contents body digits (true :: out)) true out rfl check)
    have len : word.length = 2 * (encodeNat n).length + 1 + body.length := by
      rw [wire, List.length_append, BinaryNatLists.encodeNat, BinaryNatLists.frame_length]
    have bounded := run.mono (steps_le _ _ _ len)
    by_cases fits : n ≤ body.length <;> simpa [Option.filter, fits, digits, routine, contents] using bounded

end LeanNPHardness.MachinePrimitives.CountFits
