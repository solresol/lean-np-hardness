import LeanNPHardness.CanonicalNatListMachine

/-!
# Checking counted rows of canonical natural lists

An eighth stack holds the outer count while the seven-stack list recognizer
checks each row. Its verdict controls the next iteration. A false verdict
drains the remaining marks without inspecting another input bit.
-/

namespace LeanNPHardness.MachinePrimitives.CanonicalRowBody

open BinaryNatLists Routines

/-- Check the requested rows in order, preserving the first rejected row's suffix. -/
def inspect : ℕ → List Bool → Bool × List Bool
  | 0, word => (true, word)
  | n + 1, word =>
    match CanonicalNatList.inspect word with
    | (true, tail) => inspect n tail
    | (false, tail) => (false, tail)

private theorem row_spec (word rest : List Bool) :
    CanonicalNatList.inspect word = (true, rest) ↔
      ∃ row, word = encodeNatList row ++ rest := by
  simp only [CanonicalNatList.inspect_eq_decode, decodeCanonicalNatListPrefix_eq_some_iff]

/-- A successful traversal consumes exactly the requested list encodings in source order. -/
theorem inspect_eq_true_iff (n : ℕ) (word rest : List Bool) :
    inspect n word = (true, rest) ↔
      ∃ rows : List (List ℕ), rows.length = n ∧ word = rows.flatMap encodeNatList ++ rest := by
  induction n generalizing word with
  | zero => simp [inspect]
  | succ n ih =>
    constructor
    · intro h
      generalize heq : CanonicalNatList.inspect word = result
      obtain ⟨ok, tail⟩ := result
      -- Recover the first row and then the remaining rows from their success contracts.
      cases ok with
      | false => simp_all [inspect]
      | true =>
        obtain ⟨row, wire⟩ := (row_spec word tail).mp heq
        obtain ⟨rows, len, body⟩ := (ih tail).mp (by simpa [inspect, heq] using h)
        exact ⟨row :: rows, by simp [len], by simp [wire, body, List.append_assoc]⟩
    · rintro ⟨rows, len, rfl⟩
      cases rows with
      | nil => simp at len
      | cons row rows =>
        simp only [List.length_cons, Nat.succ.injEq] at len
        rw [List.flatMap_cons, List.append_assoc, inspect,
          (row_spec _ _).mpr ⟨row, rfl⟩]
        exact (ih _).mpr ⟨rows, len, rfl⟩

/-- The verdict and successful suffix agree with the pure counted row-body reader. -/
theorem inspect_eq_decode (n : ℕ) (word rest : List Bool) :
    inspect n word = (true, rest) ↔
      ∃ rows, decodeCountedBody decodeCanonicalNatListPrefix n word = some (rows, rest) := by
  rw [inspect_eq_true_iff]
  apply exists_congr
  intro rows
  apply Iff.symm
  apply decodeCountedBody_eq_some_iff (fun {_ _ _} => decodeCanonicalNatListPrefix_eq_some_iff)
  intro row
  rw [encodeNatList_length]
  exact (natWireSize_pos row.length).trans_le (Nat.le_add_right _ _)

private abbrev Extra := fun (_ : Unit) => Bool
abbrev Alphabet := ExtendedAlphabet (Γ := CountFits.Alphabet) Extra
private abbrev remaining : CountFits.Stack ⊕ Unit := .inr ()
private abbrev output : CountFits.Stack ⊕ Unit := .inl (.inr .output)

private instance : Fintype (Alphabet output) := inferInstanceAs (Fintype Bool)
private instance : DecidableEq (Alphabet output) := inferInstanceAs (DecidableEq Bool)

/-- The outer count is disjoint from the inner count and its binary workspace. -/
def contents (word : List Bool) (n : ℕ) (out : List Bool) : Stacks Alphabet :=
  extendedStacks Extra (CountFits.contents word [] out) (fun _ => CountHeader.marks n)

private def afterVerdict (ok : Bool) : Routine Alphabet :=
  if ok then seq (popOne remaining) (extend Extra CanonicalNatList.routine)
  else seq (drain remaining) (pushList output [false])

private def body : Routine Alphabet := dispatch output afterVerdict

/-- Start with an accepting verdict, including when there are no rows. -/
def routine : Routine Alphabet := seq (pushList output [true]) (loop remaining body)

/-- Replace the caller output while leaving the unread input and row count intact. -/
theorem set_out (word : List Bool) (n : ℕ) (out newOut : List Bool) :
    Function.update (contents word n out) output newOut = contents word n newOut := by
  funext k
  rcases k with (k | k) | u
  · cases k <;> rfl
  · cases k <;> rfl
  · cases u; rfl

private theorem set_count (word : List Bool) (n m : ℕ) (out : List Bool) :
    Function.update (contents word n out) remaining (CountHeader.marks m) =
      contents word m out := by
  funext k; cases k with
  | inl k => rfl
  | inr k => cases k; rfl

private theorem nonempty (word out : List Bool) (n : ℕ) :
    contents word (n + 1) out remaining ≠ [] := by
  change List.replicate (n + 1) true ≠ []
  simp

private theorem next_row (n : ℕ) (word out : List Bool) :
    body.ExitsLE (contents word (n + 1) (true :: out)) (CanonicalNatList.timeBound word.length + 2)
      (contents (CanonicalNatList.inspect word).2 n ((CanonicalNatList.inspect word).1 :: out)) := by
  have pop : (popOne (Γ := Alphabet) remaining).Exits (contents word (n + 1) out) 1
      (contents word n out) := by
    convert popOne_exits (Γ := Alphabet) remaining _ using 1
    simpa [CountHeader.marks, List.replicate_succ, contents, remaining] using
      (set_count word (n + 1) n out).symm
  obtain ⟨t, bound, row⟩ := CanonicalNatList.raw_exits word out
  have check := extend_exits Extra _ (fun _ => CountHeader.marks n) row
  have call := seq_exits _ _ pop check
  change (afterVerdict true).Exits (contents word (n + 1) out) (1 + t) _ at call
  rw [← set_out word (n + 1) (true :: out) out] at call
  have step := dispatch_exits (Γ := Alphabet) output afterVerdict
    (contents word (n + 1) (true :: out)) true out rfl call
  exact step.le.mono (by omega)

private theorem stop_after_failure (n : ℕ) (word out : List Bool) :
    (loop remaining body).ExitsLE (contents word n (false :: out)) (2 * n + 5)
      (contents word 0 (false :: out)) := by
  cases n with
  | zero => exact (loop_exits_nil remaining body _ rfl).le.mono (by decide)
  | succ n =>
    have clear : (drain (Γ := Alphabet) remaining).Exits (contents word (n + 1) out)
        (2 * (n + 1) + 1) (contents word 0 out) := by
      convert drain_exits (Γ := Alphabet) remaining _ using 1
      · simp [contents, remaining, CountHeader.marks]
      · exact (set_count word (n + 1) 0 out).symm
    have push := pushList_exits (Γ := Alphabet) output [false] (contents word 0 out)
    rw [set_out] at push
    have doneRun := seq_exits _ _ clear push
    change (afterVerdict false).Exits (contents word (n + 1) out) _ _ at doneRun
    rw [← set_out word (n + 1) (false :: out) out] at doneRun
    have step := dispatch_exits (Γ := Alphabet) output afterVerdict
      (contents word (n + 1) (false :: out)) false out rfl doneRun
    exact (loop_exits_cons remaining body (nonempty _ _ _) step
      (loop_exits_nil remaining body _ rfl)).le.mono (by omega)

private theorem loop_exits (n N : ℕ) (word out : List Bool) (hw : word.length ≤ N) :
    (loop remaining body).ExitsLE (contents word n (true :: out))
      (n * (CanonicalNatList.timeBound N + 3) + 5)
      (contents (inspect n word).2 0 ((inspect n word).1 :: out)) := by
  induction n generalizing word with
  | zero => exact (loop_exits_nil remaining body _ rfl).le.mono (by simp)
  | succ n ih =>
    have cost : CanonicalNatList.timeBound word.length ≤ CanonicalNatList.timeBound N := by
      unfold CanonicalNatList.timeBound
      exact Nat.add_le_add_right (Nat.mul_le_mul hw (by omega)) _
    have step := next_row n word out
    generalize h : CanonicalNatList.inspect word = result at step
    obtain ⟨ok, tail⟩ := result
    cases ok with
    | false =>
      have run := loop_exitsLE_cons remaining body (nonempty _ _ _) step (stop_after_failure n tail out)
      have reserve := Nat.mul_le_mul_left n (show 2 ≤ CanonicalNatList.timeBound N + 3 by omega)
      simpa only [inspect, h] using run.mono
        (m := (n + 1) * (CanonicalNatList.timeBound N + 3) + 5) (by rw [Nat.add_mul]; omega)
    | true =>
      obtain ⟨row, parsed⟩ := (CanonicalNatList.inspect_eq_decode word tail).mp h
      have smaller := decodeCanonicalNatListPrefix_rest_length_lt parsed
      have run := loop_exitsLE_cons remaining body (nonempty _ _ _) step (ih tail (by omega))
      simpa only [inspect, h] using run.mono
        (m := (n + 1) * (CanonicalNatList.timeBound N + 3) + 5) (by rw [Nat.add_mul]; omega)

/-- Check exactly the preloaded row count on arbitrary body bits. All marks
and inner work stacks finish empty, including on early rejection. -/
theorem raw_exits (n : ℕ) (word out : List Bool) :
    routine.ExitsLE (contents word n out) (n * (CanonicalNatList.timeBound word.length + 3) + 6)
      (contents (inspect n word).2 0 ((inspect n word).1 :: out)) := by
  have push := pushList_exits (Γ := Alphabet) output [true] (contents word n out)
  rw [set_out] at push
  exact (seq_exitsLE _ _ push.le (loop_exits n word.length word out le_rfl)).mono (by omega)

/-- Once the outer count fits the body, the bound depends only on the original body length. -/
theorem bounded_exits (n : ℕ) (word out : List Bool) (fits : n ≤ word.length) :
    routine.ExitsLE (contents word n out)
      (word.length * (word.length * (11 * word.length + 37) + 25) + 6)
      (contents (inspect n word).2 0 ((inspect n word).1 :: out)) :=
  (raw_exits n word out).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ fits) _)

end LeanNPHardness.MachinePrimitives.CanonicalRowBody
