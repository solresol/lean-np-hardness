# Automation progress log

This journal records bounded daily attempts so later runs can reuse discoveries,
avoid failed routes, and choose a materially different experiment when blocked.

## 2026-07-26 — identity cases at the machine-composition boundary

- **Starting commit:** `4c4912e2e36a0ad49be30befe14bf3f303291961`
- **Goal:** advance Milestone 1 without relying on mathlib's unfinished generic
  polynomial-time machine-composition declaration.
- **Checked increment:** added `PolytimeManyOneReduction.reflComp` and
  `PolytimeManyOneReduction.compRefl`. Both compose a reduction with the
  polynomial-time identity reduction by reusing the original checked machine
  witness; no sequential-machine construction or unproved composition result is
  used. Added pointwise map simplification theorems and axiom audits.
- **Files:** `LeanNPHardness/PolytimeComposition.lean`,
  `LeanNPHardness/Audit.lean`, `LeanNPHardness.lean`, `README.md`, and
  `THEOREM_STATUS.md`.
- **Successful checks:** targeted composition-module build passed; full
  `lake build` passed 1,133 jobs. Axiom audit reports only `propext`,
  `Classical.choice`, and `Quot.sound` for the two new constructors. The source
  scan found no `sorry`, `admit`, project-defined `axiom`, or `unsafe`;
  `proof_wanted` occurs only in a comment describing the dependency boundary.
- **Failed approaches/blockers:** no failed implementation route today. The
  generic case remains blocked on constructing and verifying a sequential
  `FinTM2`; neither the pinned mathlib revision nor
  [current upstream mathlib](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Computability/TuringMachine/Computable.lean)
  implements `TM2ComputableInPolyTime.comp` (both still mark it
  `proof_wanted`). Current upstream has also generalized the encoding arguments,
  so an eventual upstream contribution will need rebasing after the pinned proof
  works.
- **Useful API discovery:** the identity cases are definitionally the original
  function (`f ∘ id = f` and `id ∘ f = f`), so their exact
  `TM2ComputableInPolyTime` witnesses can be reused. The generic machine must
  instead combine stack indices, labels, and states, copy the first output
  through the intermediate encoding equivalences, and prove a summed polynomial
  runtime.
- **Ending state:** the identity cases are machine-checked and documented; the
  generic composition theorem and the milestone remain pending.
- **Best next experiment:** define a small machine-level lifting construction
  that embeds one `FinTM2` into a disjoint-union stack index, and prove a
  one-step simulation lemma before attempting sequential control or runtime
  composition.

## 2026-07-27 — left-machine stack embedding and step simulation

- **Starting commit:** `9193996cc34a4f0039bfabe5db5c8a315d1de0a1`
- **Goal:** implement the first machine-level component named by the previous
  entry: embed one `FinTM2` into a disjoint-union stack family and prove
  one-step preservation.
- **Checked increment:** added finite `StackIndex` and dependent
  `StackAlphabet` definitions for a pair of machines; `leftStacks` and its
  dependent-update compatibility theorem; recursive `liftLeftStmt` and
  `liftLeftCfg`; and the `liftLeft_stepAux` and `liftLeft_step` simulation
  theorems. The lift preserves the first machine's labels and state while
  leaving every second-machine stack empty.
- **Files:** `LeanNPHardness/MachineEmbedding.lean`,
  `LeanNPHardness/Audit.lean`, `LeanNPHardness.lean`,
  `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** targeted machine-embedding build passed; full
  `lake build` passed 1,134 jobs. `#print axioms` reports only `propext` and
  `Quot.sound` for `MachineComposition.liftLeft_step`. The project scan found
  no `sorry`, `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted`
  remains only in the explanatory dependency-boundary comment.
- **Failed approaches/blockers:** initial instance synthesis did not recover
  the component machines' `DecidableEq` and `Fintype` fields through the
  `StackIndex` definition; explicit local projection instances fixed it.
  `stacks` parsed as a reserved token in this Lean toolchain and was renamed
  `contents`. The dependent `Function.update` proof also required an explicit
  proof that `Sum.inl j ≠ Sum.inl k`; plain simplification did not derive it.
  Finally, the lifted `Option.map` step goal needed one explicit definitional
  reduction after rewriting the statement simulation.
- **Useful API discovery:** `TM2.stepAux` recursively evaluates an entire
  statement tree within one counted machine step. Consequently the statement
  lift must commute with every `push`, `peek`, `pop`, `load`, and `branch`
  constructor, while `goto` and `halt` are definitional. Dependent stack
  updates are the only nontrivial structural case in the left embedding.
- **Ending state:** one step of the first program is now simulated exactly in
  the combined stack family. No sequential control, intermediate-output copy,
  or runtime claim has been made.
- **Best next experiment:** implement the symmetric right-stack embedding and
  one-step simulation. Then use both simulations to design label and state
  injections for a genuinely combined program, keeping the later copy phase
  separate.

## 2026-07-28 — right-machine stack embedding and step simulation

- **Starting commit:** `0869697c5e61a9198fd8978b38d90281826ba2a2`
- **Goal:** complete the symmetric stack-level simulation needed before
  designing one combined sequential program.
- **Checked increment:** added `rightStacks`, its injection and dependent-update
  lemmas, recursive `liftRightStmt`, `liftRightCfg`, and the
  `liftRight_stepAux` and `liftRight_step` simulation theorems. The second
  machine now runs unchanged on the right side of `StackIndex first second`,
  with all first-machine stacks empty.
- **Files:** `LeanNPHardness/MachineEmbedding.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** targeted machine-embedding build passed; full
  `lake build` passed 1,134 jobs. `#print axioms` reports only `propext` and
  `Quot.sound` for `MachineComposition.liftRight_step`. The project scan found
  no `sorry`, `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted`
  remains only in the explanatory dependency-boundary comment.
- **Failed approaches/blockers:** no failed route today; the right proof reused
  the explicit component instances, non-reserved `contents` name, injected
  inequality, and final definitional reduction identified on 2026-07-27.
  The remaining blocker is no longer stack simulation: a combined machine must
  inject both label and internal-state types and add a distinct transfer phase.
- **Useful API discovery:** the left and right `TM2.stepAux` simulations are
  structurally identical after exchanging `Sum.inl` and `Sum.inr`. The
  intermediate-symbol conversion cannot be defined from two raw `FinTM2`
  values alone; it must use the first `TM2ComputableAux.outputAlphabet` and
  second `TM2ComputableAux.inputAlphabet` equivalences through the shared
  middle encoding.
- **Ending state:** either component machine now has a checked exact one-step
  simulation on its side of the combined stack family. Sequential control,
  transfer, multi-step correctness, and runtime bounds remain pending.
- **Best next experiment:** define finite combined control-label and
  phase-tagged state types, including a separate transfer label/state, at the
  `TM2ComputableAux` layer where the middle-alphabet equivalence is available.
  First prove the label and state injections preserve one component step; defer
  the actual output-copy loop.

## 2026-07-29 — finite phase control and middle-alphabet bridge

- **Starting commit:** `bf3487b76ecac4875a2b2721e4400fe6495fe8f5`
- **Goal:** define the finite control types and checked alphabet conversion
  needed before either component program can be injected into one sequential
  machine.
- **Checked increment:** added `ControlLabel` with disjoint left, transfer, and
  right phases; finite `ControlState` with phase-tagged component states and an
  optional canonical middle-alphabet symbol; total component-state projections
  with injection round trips; and `middleAlphabetEquiv`, which composes the
  first witness's output equivalence with the inverse of the second witness's
  input equivalence. Added bridge round-trip theorems and label-separation
  proofs.
- **Files:** `LeanNPHardness/MachineControl.lean`,
  `LeanNPHardness/Audit.lean`, `LeanNPHardness.lean`, `README.md`,
  `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** targeted control-module build passed; full
  `lake build` passed 1,135 jobs. `#print axioms` reports only `propext` and
  `Quot.sound` for `middleAlphabetEquiv_symm_apply_apply`. The project scan
  found no `sorry`, `admit`, project-defined `axiom`, or `unsafe`;
  `proof_wanted` remains only in the explanatory dependency-boundary comment.
- **Failed approaches/blockers:** simplification did not prove that a nested
  right-component label differs from the nested transfer label. Injecting the
  outer `Sum.inr` equality and eliminating the resulting impossible inner
  `Sum.inr = Sum.inl` equality closed the proof. No other implementation route
  failed.
- **Useful API discovery:** `FinTM2` requires only its input-stack alphabet to
  be finite; its output alphabet need not expose `Fintype`. Transfer state
  should therefore hold an `Option` symbol from the shared `FinEncoding`
  alphabet, whose finiteness is available, rather than a private output-stack
  symbol. The executable bridge is exactly
  `first.outputAlphabet.trans second.inputAlphabet.symm`.
- **Ending state:** the combined machine now has checked finite phase labels,
  finite phase state, and a reversible middle-symbol bridge. No component
  statement has yet been rewritten to use those control types, and no transfer
  loop or runtime result is claimed.
- **Best next experiment:** define a phase-preserving left-control statement
  and program lift, using `leftStateValue` to totalize state-dependent
  operations, and prove an exact one-step simulation from a left-phase
  configuration. Keep `halt` unchanged in that lemma; introduce the
  halt-to-transfer transition only in a later sequential variant.

## 2026-07-30 — first-component combined-control simulation

- **Starting commit:** `7169f0588d58c42f73f5a01a39e2d76add95cc78`
- **Goal:** inject the first machine's statements, configurations, and program
  into the combined stack, label, and state types and prove exact one-step
  preservation without yet changing halting behavior.
- **Checked increment:** added `liftLeftControlStmt`, which rewrites every stack
  index, state-dependent operation, branch, and jump into combined control;
  `liftLeftControlCfg`; total `liftLeftControlProgram`; and the
  `liftLeftControl_stepAux` and `liftLeftControl_step` simulation theorems.
  The lift deliberately maps `halt` to `halt`, isolating phase-preserving
  correctness from the later sequential halt-to-transfer transition.
- **Files:** `LeanNPHardness/MachineControlSimulation.lean`,
  `LeanNPHardness/Audit.lean`, `LeanNPHardness.lean`, `README.md`,
  `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** targeted control-simulation build passed; full
  `lake build` passed 1,136 jobs. `#print axioms` reports only `propext` and
  `Quot.sound` for `liftLeftControl_step`. The project scan found no `sorry`,
  `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted` remains only in
  the explanatory dependency-boundary comment.
- **Failed approaches/blockers:** the final program-step rewrite initially
  failed because the total program still contained a match on
  `leftLabel first second label`; unfolding `leftLabel` exposed `Sum.inl` and
  reduced the match. No statement-constructor proof failed.
- **Useful API discovery:** `leftStateValue` makes all lifted state functions
  total by returning the first machine's declared initial state outside the
  left phase. On an injected `leftState`, its round-trip simp theorem reduces
  every `push`, `peek`, `pop`, `load`, branch, and jump exactly to the original
  operation. A phase-preserving halt theorem can therefore be proved before
  introducing any sequential behavior.
- **Ending state:** the first component now executes exactly inside the full
  combined control types. The second component still has only the earlier
  stack-level simulation; transfer control, multi-step correctness, and
  runtime bounds remain pending.
- **Best next experiment:** implement the symmetric phase-preserving
  right-control statement, configuration, and total-program lift with exact
  one-step simulation. Reuse the explicit `rightLabel` unfolding at the final
  program match, then begin a separate left-halt-to-transfer variant.

## 2026-08-02 — second-component combined-control simulation

- **Starting commit:** `a28b57f2eba67abdfb175d134f683399ac525cd9`
- **Goal:** complete the symmetric phase-preserving injection of the second
  machine into the combined stack, label, and state types before introducing
  transfer behavior.
- **Checked increment:** added `liftRightControlStmt`, which rewrites every
  second-machine stack index, state-dependent operation, branch, and jump into
  combined control; `liftRightControlCfg`; total
  `liftRightControlProgram`; and the `liftRightControl_stepAux` and
  `liftRightControl_step` simulation theorems. Like the left lift, the
  construction preserves `halt`, keeping transfer semantics separate.
- **Files:** `LeanNPHardness/MachineControlSimulation.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** targeted control-simulation and audit builds passed;
  full `lake build` passed 1,136 jobs. `#print axioms` reports only `propext`
  and `Quot.sound` for `liftRightControl_step`. The Lean-source scan found no
  `sorry`, `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted`
  occurs only in the explanatory dependency-boundary comment.
- **Failed approaches/blockers:** the first final-step proof did not unfold
  `liftRightControlProgram`, so rewriting with `liftRightControl_stepAux`
  could not match the target. Adding that definition to the explicit
  simplification list reduced the nested injected label and closed the proof.
  No transfer or runtime blocker was attempted in this increment.
- **Useful API discovery:** unfolding `rightLabel` alone exposes the nested
  `Sum.inr (Sum.inr label)`, but the total program match still needs
  `liftRightControlProgram` unfolded explicitly. Once reduced, all statement
  cases follow the left proof with `rightStateValue_rightState` and
  `rightStacks_update`.
- **Ending state:** both component programs now have exact, checked one-step
  simulations in the full combined control types. Transfer control,
  multi-step correctness, and polynomial runtime bounds remain pending.
- **Best next experiment:** define a separate first-program lift that changes
  only `halt` into a jump to `transferLabel`, then prove that non-halting
  statements still simulate the first machine and that a halting statement
  enters a canonical transfer configuration. Do not combine output copying or
  runtime accounting into that first transfer increment.

## 2026-08-03 — checked left-halt transition into transfer control

- **Starting commit:** `1e90d19f6c58deec211e7e878ca439ae5bf38ac8`
- **Goal:** implement the previously isolated control transition from a
  completed first-machine statement into the transfer phase, without yet
  claiming output copying or runtime composition.
- **Checked increment:** added `liftLeftThenTransferStmt`, which differs from
  the phase-preserving lift only by redirecting reached `halt` leaves to
  `transferLabel`; `liftLeftThenTransferCfg` and `leftTransferEntryCfg`; the
  exact statement theorem `liftLeftThenTransfer_stepAux`; and the program
  theorem `liftLeftThenTransfer_step` with separate running and halted
  corollaries. Continuing steps reduce to `liftLeftControlCfg`, while a
  halting result enters the canonical transfer-labelled configuration with
  the injected first-machine state and stacks.
- **Files:** `LeanNPHardness/MachineControlSimulation.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** targeted control-simulation and audit build passed;
  full `lake build` passed 1,136 jobs. `#print axioms` reports only `propext`
  and `Quot.sound` for `liftLeftThenTransfer_step` and
  `liftLeftThenTransfer_step_of_halt`. The Lean-source scan found no `sorry`,
  `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted` occurs only in
  the explanatory dependency-boundary comment.
- **Failed approaches/blockers:** no proof route failed in this increment.
  The Coq comparison development composes its reduction at the library
  relation level and does not provide evidence for this mathlib-specific
  machine construction. The new combined program deliberately still halts if
  the transfer label itself is stepped: transfer execution and its runtime
  remain unimplemented.
- **Useful API discovery:** because `TM2.stepAux` evaluates a whole statement
  tree in one counted step, recursively replacing `halt` gives one exact
  theorem covering nested branches; no static no-halt predicate is needed.
  Mathlib's `TMToPartrec.move₂` preserves stack order using a dedicated
  reversal stack and two moves, indicating that the generic middle-output
  transfer will need explicit scratch storage rather than a single direct
  source-to-target move.
- **Ending state:** execution of the first component can now continue at an
  injected left label or enter transfer control on halt, with both cases
  machine-checked and audited. No middle symbols are copied yet.
- **Best next experiment:** define finite scratch-stack and two-stage transfer
  control types sufficient for an order-preserving copy. First prove that the
  existing left and right stack injections still embed into the extended
  layout; defer the transfer loop and multi-step runtime proof until those
  structural lemmas build.

## 2026-08-04 — two-stage transfer control and scratch-stack embedding

- **Starting commit:** `d56e608fa83fac95d89ae9ceac17b8173242909d`
- **Goal:** add the finite control and stack structure needed for an
  order-preserving intermediate-output copy, while deferring the copy loop and
  runtime proof.
- **Checked increment:** replaced the single transfer label payload with finite
  `TransferPhase.reverseOutput` and `TransferPhase.fillInput` stages, preserving
  `transferLabel` as the entry stage and adding the distinct `fillInputLabel`.
  Added `TransferStackIndex` and `TransferStackAlphabet`, which extend the two
  component stack families with one scratch stack over the shared middle
  alphabet. Added first- and second-machine embeddings, their projection
  lemmas, the generic `extendStacks_update` theorem, and checked
  `transferLeftStacks_update` and `transferRightStacks_update` corollaries.
- **Files:** `LeanNPHardness/MachineControl.lean`,
  `LeanNPHardness/MachineTransfer.lean`, `LeanNPHardness/Audit.lean`,
  `LeanNPHardness.lean`, `README.md`, `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** targeted transfer, control-simulation, and audit build
  passed 1,135 jobs; full `lake build` passed 1,137 jobs. The new axiom audits
  report only `propext` and `Quot.sound` for the label-separation and
  component-update theorems. The Lean-source scan found no `sorry`, `admit`,
  project-defined `axiom`, or `unsafe`; `proof_wanted` remains only in the
  explanatory dependency-boundary comment.
- **Failed approaches/blockers:** directly proving each nested component update
  by case-splitting the extended index left residual dependent
  `Function.update` goals. Factoring out the generic `extendStacks_update`
  theorem removed the duplicate nested reasoning and both corollaries then
  reduced by rewriting. No transfer execution or runtime result was attempted.
- **Useful API discovery:** mathlib's `TMToPartrec.move₂` performs an
  order-preserving move as two reversals through a dedicated scratch stack.
  Here the scratch alphabet can be the shared finite `FinEncoding` alphabet
  `Γ₁`; transfer state already holds `Option Γ₁`, so later steps can convert
  private output symbols into canonical symbols and then into private input
  symbols without identifying the component alphabets. The comparison Coq
  development constructs its concrete compiler reduction with
  `reducesPolyMO_intro` and composes at the reduction-relation level; it does
  not supply a reusable machine-stack transfer construction for this Lean API.
- **Ending state:** the combined control has two checked transfer stages and the
  component stacks have checked embeddings into a finite scratch-extended
  layout. The transfer statements, multi-step correctness, composed `FinTM2`,
  and polynomial runtime remain pending.
- **Best next experiment:** define a generic statement/configuration lift from
  `StackAlphabet` to `TransferStackAlphabet` that leaves the scratch stack
  untouched, and prove a one-step simulation. This should transport both
  existing component-control simulations to the final stack layout before the
  transfer loop is implemented.

## 2026-08-05 — generic scratch-stack program simulation

- **Starting commit:** `6473f3bc46d10d2ea34d8ca1009b612cda47ae5d`
- **Goal:** transport arbitrary combined-control statements and configurations
  into the scratch-extended stack layout without yet implementing the transfer
  loop.
- **Checked increment:** added `liftScratchStmt`, `liftScratchCfg`, and
  `liftScratchProgram`, together with exact statement- and program-step
  simulations `liftScratch_stepAux` and `liftScratch_step`. The configuration
  lift preserves an arbitrary scratch-stack value, so the theorem applies both
  before transfer (empty scratch) and around later phases with live scratch
  contents.
- **Files:** `LeanNPHardness/MachineTransfer.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** targeted transfer and audit builds passed; full
  `lake build` passed 1,137 jobs. `#print axioms` reports only `propext` and
  `Quot.sound` for `liftScratch_step`. `git diff --check` passed. The
  Lean-source scan found no `sorry`, `admit`, project-defined `axiom`, or
  `unsafe`; `proof_wanted` remains only in the explanatory
  dependency-boundary comment.
- **Failed approaches/blockers:** no proof route failed. The actual output-copy
  statement and its multi-step correctness were deliberately not attempted in
  this increment. The Coq comparison still supplies only relation-level
  composition, not this mathlib-specific machine construction.
- **Useful API discovery:** `TM2.stepAux` again permits a constructor-by-
  constructor simulation, and `extendStacks_update` is sufficient for both
  dependent update cases. For the next transfer loop, `FinEncoding` supplies a
  `Fintype` alphabet but not an arbitrary inhabitant. A statement that branches
  on `Option Γ₁` therefore cannot totalize its later `push` writer by assuming a
  default symbol; a finite control label carrying the actual symbol is the
  cleaner route.
- **Ending state:** every existing combined-control program can now execute
  unchanged on the final scratch-extended stack family with an exact checked
  one-step theorem. Intermediate symbols are not yet copied and no runtime
  claim has been made.
- **Best next experiment:** introduce a finite transfer-action label carrying
  a canonical `Γ₁` symbol for push steps, then prove one reverse-output
  iteration for both nonempty and empty source stacks. This avoids an
  unjustified `Inhabited Γ₁` assumption and keeps the fill-input stage separate.

## 2026-08-06 — checked reverse-output transfer iteration

- **Starting commit:** `745b81a3f188e12060ffccbfba979740abcb9f25`.
- **Goal:** implement the first executable transfer loop increment: finite
  symbol-carrying control plus exact nonempty and empty reverse-output cases.
- **Checked increment:** added finite `TransferAction`, including a
  `reversePush (Option Γ₁)` action that needs no arbitrary middle-alphabet
  inhabitant; total transfer-state projection; generic scratch replacement;
  `reverseOutputStmt`, `reversePushStmt`, and the isolated
  `reverseOutputProgram`; and exact two-step theorems
  `reverseOutput_iteration_nonempty` and `reverseOutput_iteration_empty`.
  The nonempty case removes the first output head, converts it with
  `first.outputAlphabet`, and pushes it onto scratch. The empty case advances
  to `fillInput` without changing scratch.
- **Files:** `LeanNPHardness/MachineControl.lean`,
  `LeanNPHardness/MachineTransfer.lean`, `LeanNPHardness/Audit.lean`,
  `README.md`, `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** targeted control, transfer, and audit builds passed;
  full `lake build` passed 1,137 jobs; `git diff --check` passed. The new axiom
  audits report `propext`, `Classical.choice`, and `Quot.sound`. The Lean-source
  scan found no `sorry`, `admit`, project-defined `axiom`, or `unsafe`;
  `proof_wanted` remains only in the existing explanatory comment.
- **Failed approaches/blockers:** initial label-separation simplification did
  not unfold the new nested action injection, so the proof now injects the
  `Sum` equality and the `TransferAction.phase` equality explicitly. Initial
  transfer-step simplification also left dependent `Function.update` terms;
  unfolding `transferLeftIndex` after `extendStacks_update` closed them. A
  scratch-update lemma oriented with an unconstrained old scratch value made
  rewriting ambiguous; orienting it from the explicit update to the extended
  stack and adding `extendStacks_scratch` removed the metavariable. The
  fill-input loop and multi-step whole-list theorem remain unimplemented.
- **Useful API discovery:** one `TM2.step` can pop and translate the source
  symbol, but a second label is required to push it because a state-dependent
  push writer must be total. Carrying `Option Γ₁` in the finite label handles
  both the concrete-symbol and exhausted-source cases without `Inhabited Γ₁`.
  Rechecking `phd-thesis-coq/theories/Hardness.v` confirmed that the comparison
  development still composes through `reducesPolyMO_intro` and `red_NPhard`; it
  provides no machine-stack copy proof for this mathlib API.
- **Ending state:** one reverse-output iteration is executable, checked, and
  audited for both source shapes. Repeated execution, the scratch-to-second-
  input phase, composed `FinTM2`, and polynomial runtime remain pending.
- **Best next experiment:** add a finite fill-input push action carrying the
  canonical scratch head, convert it with `second.inputAlphabet.symm`, and
  prove exact nonempty and empty two-step fill-input iterations. Then formulate
  whole-list reachability separately.

## 2026-08-07 — checked fill-input transfer iteration

- **Starting commit:** `5bcaa737ed38c260124506e1e0aad080c93edd5b`.
- **Goal:** implement the second executable transfer stage with exact
  nonempty and empty two-step behavior, without yet claiming whole-list
  reachability or a composed machine.
- **Checked increment:** added the finite symbol-carrying `fillPush` action,
  `fillInputStmt`, `fillPushStmt`, the complete two-stage `transferProgram`,
  and `rightEntryCfg`. Proved `fillInput_iteration_nonempty`, which pops the
  canonical scratch head, converts it with `second.inputAlphabet.symm`, and
  pushes it onto `second.tm.k₀`; and `fillInput_iteration_empty`, which resets
  the second state to `second.tm.initialState` and enters `second.tm.main`.
- **Files:** `LeanNPHardness/MachineControl.lean`,
  `LeanNPHardness/MachineTransfer.lean`, `LeanNPHardness/Audit.lean`,
  `README.md`, `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** targeted transfer and audit builds passed; full
  `lake build` passed 1,137 jobs; `git diff --check` passed. The new axiom
  audits report `propext`, `Classical.choice`, and `Quot.sound` for the
  nonempty theorem, and `propext` and `Quot.sound` for the empty theorem. The
  Lean-source scan found no `sorry`, `admit`, project-defined `axiom`, or
  `unsafe`; `proof_wanted` remains only in the existing explanatory comment.
- **Failed approaches/blockers:** initially retaining the old program name as
  an abbreviation did not unfold the new dispatcher far enough in existing
  proofs; stating the iteration theorems directly over `transferProgram`
  exposed the concrete action cases. The scratch-pop goals also needed
  explicit list simplification, and the dependent second-stack push needed
  `transferRightIndex` exposed before applying `extendStacks_update`. No
  semantic or API blocker remains for this stage. Whole-list execution and
  runtime accounting are still unproved.
- **Useful API discovery:** `FinTM2.main` and `FinTM2.initialState` are exactly
  the control values required after transfer exhaustion. A canonical `Γ₁`
  symbol is converted to the private second-input alphabet by
  `second.inputAlphabet.symm`; two stack reversals therefore restore the
  original encoded-list order. Rechecking
  `phd-thesis-coq/theories/Hardness.v` again found only relation-level
  construction via `reducesPolyMO_intro` and `red_NPhard`, not a reusable
  machine-stack transfer proof.
- **Ending state:** both per-symbol transfer phases and both exhaustion
  transitions are executable, checked, and audited. The intermediate-output
  transfer loop remains pending until repeated whole-list execution is proved.
- **Best next experiment:** prove a whole-list `fillInput` reachability theorem
  by induction, with an exact `2 * scratch.length + 2` step count and an input
  accumulator; then prove the reverse-output whole-list theorem and combine
  them into the order-preserving transfer result.

## 2026-08-08 — exact whole-list fill-input execution

- **Starting commit:** `3f2ccabb51f9804e403ccb4b3046805e17c269db`.
- **Goal:** lift the checked two-step fill-input iterations to an exact
  whole-list execution theorem while preserving an existing second-input
  accumulator.
- **Checked increment:** added `fillInput_whole_list`. For arbitrary scratch
  contents, it proves that iterating the lifted transfer step exactly
  `2 * scratch.length + 2` times empties scratch, enters the second machine's
  initial control configuration, and replaces its input stack by
  `(scratch.map second.inputAlphabet.symm).reverse ++ input`. The theorem is
  proved by list induction using the existing nonempty and exhaustion
  iterations, so it records both execution and output order.
- **Files:** `LeanNPHardness/MachineTransfer.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** a standalone proof probe passed; targeted transfer
  and audit builds passed; full `lake build` passed 1,137 jobs;
  `git diff --check` passed. `#print axioms` reports only `propext`,
  `Classical.choice`, and `Quot.sound` for `fillInput_whole_list`. The
  Lean-source scan found no `sorry`, `admit`, project-defined `axiom`, or
  `unsafe`; `proof_wanted` remains only in the existing explanatory comment.
- **Failed approaches/blockers:** no proof route failed. An exploratory API
  check confirmed that this pinned mathlib has no `Function.update_same`
  theorem under that name, but the induction does not need it. The full
  order-preserving transfer theorem remains pending on the symmetric
  reverse-output whole-list execution result.
- **Useful API discovery:** `Function.iterate_add_apply` composes the exact
  two-step iteration with the induction hypothesis in the needed order.
  `List.reverse_cons` and associativity then normalize the accumulator result.
  Rechecking `phd-thesis-coq/theories/Hardness.v` found only relation-level
  construction through `reducesPolyMO_intro` and `red_NPhard`, not a reusable
  machine-stack transfer proof for this mathlib API.
- **Ending state:** whole-list fill-input execution is machine-checked,
  documented, and audited; the broader intermediate-output transfer loop and
  composed machine remain pending.
- **Best next experiment:** prove an exact whole-list reverse-output theorem
  with source and scratch accumulators, yielding the converted source in
  reverse order on scratch after `2 * output.length + 2` steps. Then compose it
  with `fillInput_whole_list` to obtain the first complete order-preserving
  transfer theorem and its summed exact step count.

## 2026-08-09 — exact whole-list reverse-output execution

- **Starting commit:** `d675fe391b9f19684d90a983082e87d6d0bf5a1c`.
- **Goal:** lift the checked two-step reverse-output iterations to an exact
  whole-list execution theorem while preserving existing scratch contents.
- **Checked increment:** added `reverseOutput_whole_list`. For an arbitrary
  first-output list and scratch accumulator, it proves that iterating the
  transfer step exactly `2 * output.length + 2` times empties the first output
  stack, enters `fillInput`, and produces
  `(output.map first.outputAlphabet).reverse ++ scratch`. The theorem is proved
  by list induction from the existing nonempty and exhaustion iterations.
- **Files:** `LeanNPHardness/MachineTransfer.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** targeted transfer and audit build passed 1,135 jobs;
  full `lake build` passed 1,137 jobs; `git diff --check` passed.
  `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`
  for `reverseOutput_whole_list`. The Lean-source scan found no `sorry`,
  `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted` remains only in
  the existing explanatory dependency-boundary comment.
- **Failed approaches/blockers:** no proof route failed. The complete
  order-preserving transfer theorem remains pending on composing this result
  with `fillInput_whole_list`; the composed `FinTM2` and polynomial runtime
  remain later blockers.
- **Useful API discovery:** the same `Function.iterate_add_apply` decomposition
  used by the fill-input proof composes each exact two-step reverse iteration
  with the induction hypothesis. `List.reverse_cons` and append associativity
  normalize the scratch accumulator without an auxiliary list lemma.
  Rechecking `phd-thesis-coq/theories/Hardness.v` found only relation-level
  construction through `reducesPolyMO_intro` and `red_NPhard`, not a reusable
  whole-list machine-transfer proof for this mathlib API.
- **Ending state:** both transfer phases now have exact whole-list execution
  theorems with accumulator and step-count specifications, but the combined
  order-preserving theorem is not yet claimed.
- **Best next experiment:** compose `reverseOutput_whole_list` with
  `fillInput_whole_list`, simplifying the two reversals and both alphabet
  equivalences to prove that a source output list is prepended in its original
  order to the second input stack with the summed exact step count.

## 2026-08-10 — complete order-preserving intermediate transfer

- **Starting commit:** `2a95106fdfa11258046ce9457d65536407942def`.
- **Goal:** compose the two checked whole-list transfer phases into one exact,
  order-preserving intermediate-output theorem.
- **Checked increment:** added `transfer_whole_list`. Starting with empty
  scratch storage, it consumes the first output stack, converts its symbols
  through `middleAlphabetEquiv`, prepends them in their original order to the
  existing second input stack, empties scratch, and enters the second machine's
  initial control configuration in exactly `4 * output.length + 4` steps.
- **Files:** `LeanNPHardness/MachineTransfer.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** direct transfer-module checking passed; targeted
  transfer and audit build passed 1,135 jobs; full `lake build` passed 1,137
  jobs; `git diff --check` passed. `#print axioms` reports only `propext`,
  `Classical.choice`, and `Quot.sound` for `transfer_whole_list`. The
  Lean-source scan found no `sorry`, `admit`, project-defined `axiom`, or
  `unsafe`; `proof_wanted` remains only in the existing explanatory comment.
- **Failed approaches/blockers:** implicit inference for the dependent
  `Function.update_comm` call selected `Type` as the index; explicitly naming
  the two disjoint `Sum` indices fixed it. The first phase theorem retained a
  syntactic `scratch ++ []`, so a typed `simpa` intermediate was needed before
  rewriting with `fillInput_whole_list`. Running the audit directly before
  rebuilding the transfer module read its stale `.olean` and could not find
  the new declaration; the targeted Lake build refreshed dependencies. Generic
  machine construction and polynomial runtime accounting remain pending.
- **Useful API discovery:** `Function.iterate_add_apply` composes the fill
  phase after the reverse phase when the total count is written as fill steps
  plus reverse steps. `Function.update_comm` works for the dependent stack
  family once both distinct indices are explicit. `List.map_reverse`,
  `List.map_map`, and the definition of `middleAlphabetEquiv` reduce the two
  reversals and alphabet conversions to the order-preserving map. The Coq
  comparison still composes `reducesPolyMO` through its higher-level
  `polyTimeComputable` relation and provides no corresponding TM2 stack-copy
  proof.
- **Ending state:** the intermediate-output transfer loop is complete,
  machine-checked, documented, and audited. A total composed `FinTM2`, its
  multi-step component simulation, and its polynomial runtime bound remain.
- **Best next experiment:** define the final scratch-layout program that
  dispatches left labels through the halt-to-transfer lift, transfer labels
  through `transferProgram`, and right labels through the right-control lift.
  First prove exact one-step simulations for the left and right dispatch cases;
  defer the `FinTM2` runtime witness until that total program builds.

## 2026-08-11 — total composition program and finite machine

- **Starting commit:** `516000d93cafcab18e084b67fb787c9244fb0a50`.
- **Goal:** assemble the checked component and transfer programs on the final
  scratch layout, then verify exact left- and right-phase dispatch before
  attempting whole-computation or runtime proofs.
- **Checked increment:** added `compositionProgram`, a total dispatcher for
  left, transfer-action, and right labels; `compositionMachine`, the resulting
  finite machine with the first input and second output stacks exposed; and
  `compositionAux`, which records the external alphabet equivalences without
  claiming computation or runtime. Proved the pointwise dispatch lemmas and
  exact `compositionProgram_left_step` and `compositionProgram_right_step`
  simulations, preserving arbitrary scratch contents.
- **Files:** `LeanNPHardness/MachineCompositionProgram.lean`,
  `LeanNPHardness/Audit.lean`, `LeanNPHardness.lean`, `README.md`,
  `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** targeted program and audit builds passed; full
  `lake build` passed 1,138 jobs; `git diff --check` passed. Axiom audit reports
  `propext`, `Classical.choice`, and `Quot.sound` for `compositionAux`, and only
  `propext` and `Quot.sound` for both component-step theorems. The Lean-source
  scan found no `sorry`, `admit`, project-defined `axiom`, or `unsafe`;
  `proof_wanted` remains only in the existing explanatory comment.
- **Failed approaches/blockers:** after rewriting with the two existing
  statement simulations, Lean retained explicit configuration structure on one
  side of each component-step goal; a final definitional `rfl` closed both.
  No semantic blocker was encountered. Whole-run component simulation,
  transfer execution under the total dispatcher, and polynomial runtime remain
  unproved.
- **Useful API discovery:** the final machine requires only `[Fintype Γ₁]`,
  which is available from the shared middle `FinEncoding`; the input-stack
  finiteness field reduces definitionally to `first.tm.Γk₀Fin`. Transfer actions
  can be delegated definitionally to `transferProgram`, while left and right
  statements reuse `liftScratchStmt`. The Coq comparison still composes via
  `reducesPolyMO_intro` and `polyTimeComputable`, and pinned mathlib still marks
  `TM2ComputableInPolyTime.comp` as `proof_wanted`, so neither supplies Lean
  evidence for this machine layer.
- **Ending state:** the full finite machine structure now builds and both
  component phases have exact one-step semantics under its total program. No
  claim yet states that `compositionAux` computes function composition or has a
  polynomial runtime.
- **Best next experiment:** transport `transfer_whole_list` from
  `transferProgram` to `compositionProgram` by proving that every reachable
  transfer-action configuration takes the same next step. Then lift the left
  and right one-step simulations to exact repeated execution before combining
  the phase runtimes.

## 2026-08-12 — exact transfer execution under total dispatch

- **Starting commit:** `85c5c181662b2d33eb71b3a22e8a05bd44d2810c`.
- **Goal:** transport the complete intermediate-stack transfer proof from the
  isolated transfer program to the total composition dispatcher without
  assuming that the two programs are globally equal.
- **Checked increment:** added `compositionProgram_transfer_step`, exact
  two-step iteration lemmas for nonempty and exhausted reverse-output and
  fill-input stages, whole-list dispatcher theorems for both stages, and the
  headline `compositionProgram_transfer_whole_list`. The total program now
  consumes the first output, preserves its order through the alphabet bridge,
  prepends it to the second input, empties scratch, and enters the second
  machine's initial control configuration in exactly
  `4 * output.length + 4` steps.
- **Files:** `LeanNPHardness/MachineCompositionProgram.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** the targeted composition-program build passed 1,132
  jobs; the audit build passed 1,136 jobs; full `lake build` passed 1,138
  jobs; and `git diff --check` passed. `#print axioms` reports `propext` and
  `Quot.sound` for `compositionProgram_transfer_step`, and additionally
  `Classical.choice` for the three dispatcher whole-list theorems. The source
  scan found no `sorry`, `admit`, project-defined `axiom`, or `unsafe`;
  `proof_wanted` occurs only in the existing explanatory dependency-boundary
  comment.
- **Failed approaches/blockers:** no Lean proof route failed. The first status
  draft incorrectly described the definitional one-step bridge as axiom-free;
  its explicit audit showed `propext` and `Quot.sound`, and the status was
  corrected before commit. Repeated component execution and polynomial
  runtime composition remain unproved.
- **Useful API discovery:** `compositionProgram` and `transferProgram` are
  definitionally equal at every injected `TransferAction` label, which gives
  the one-step bridge by `rfl`. They are not globally equal as functions, so
  exact iteration must follow the reachable action configurations; reusing the
  prior two-step and list-induction decomposition provides that evidence. The
  Coq comparison still composes with `reducesPolyMO_intro` and `red_NPhard`,
  while mathlib's `TM2ComputableInPolyTime.comp` remains `proof_wanted`.
- **Ending state:** all three phases of the finite composition program now
  have checked local semantics, and the complete transfer phase has an exact
  multi-step theorem under the actual total dispatcher. No computation or
  polynomial-runtime claim has been added to `compositionAux`.
- **Best next experiment:** prove an exact repeated-execution lift for the
  first component that ends at the transfer entry after the original machine
  halts, then prove the symmetric second-component lift. Keep these execution
  theorems separate from the later sum-of-polynomials runtime construction.

## 2026-08-13 — exact repeated first-component execution

- **Starting commit:** `41bbee6e21b1d19f397cf8539d47955eab0cc4f4`.
- **Goal:** lift an arbitrary exact first-machine run through the total
  composition dispatcher, preserving its step count and redirecting a halted
  endpoint into transfer.
- **Checked increment:** added `compositionProgram_left_run`, which reproduces
  any finite run starting at a live first-machine label in exactly the same
  number of dispatcher steps while preserving scratch contents. Added the
  halted-endpoint corollary `compositionProgram_left_run_to_transfer` and the
  `EvalsTo` adapter `compositionProgram_left_evalsTo_transfer`, whose recorded
  step count is definitionally the original witness's count.
- **Files:** `LeanNPHardness/MachineCompositionExecution.lean`,
  `LeanNPHardness/Audit.lean`, `LeanNPHardness.lean`, `README.md`,
  `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** direct execution-module checking passed; the targeted
  execution and audit build passed 1,137 jobs; full `lake build` passed 1,139
  jobs; and `git diff --check` passed. The Lean-source scan found no `sorry`,
  `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted` remains only in
  the existing explanatory dependency-boundary comment. `#print axioms`
  reports only `propext` and `Quot.sound` for all three new declarations.
- **Failed approaches/blockers:** an initial declaration of the `EvalsTo`
  adapter as a `theorem` failed because `EvalsTo` is a structure in `Type`, not
  a proposition; defining the adapter with `def` matches mathlib's own
  execution-witness API. In the induction, a halted intermediate configuration
  cannot be passed to the live-label induction hypothesis; isolating the facts
  that a halted `TM2` configuration steps to `none` and that `none` remains
  `none` under option-bound iteration discharged this case.
- **Useful API discovery:** mathlib's `EvalsTo` stores an exact iteration count,
  so the lift can reuse `run.steps` without runtime overhead. A run that still
  produces `some` after another step cannot already be halted, which supplies
  the live-label invariant needed by the induction. The Coq comparison still
  constructs and composes reductions through `reducesPolyMO_intro` and
  `red_NPhard`; it does not provide this mathlib-specific execution lift.
- **Ending state:** complete first-machine executions now reach the canonical
  transfer entry under the actual total dispatcher with a checked, unchanged
  component step count. The symmetric repeated second-machine execution and
  the combined polynomial runtime remain pending.
- **Best next experiment:** prove an exact repeated-execution lift for the
  second component from `rightEntryCfg` to its ordinary halted output, then use
  both component witnesses and `compositionProgram_transfer_whole_list` to
  assemble an end-to-end exact step-count expression before bounding it by a
  polynomial.

## 2026-08-14 — exact repeated second-component execution

- **Starting commit:** `7e59f0b9ad72f69720394c6092472906611b4e61`.
- **Goal:** lift exact second-machine runs through the total composition
  dispatcher from the canonical entry produced by transfer, without erasing
  the first machine's residual work stacks.
- **Checked increment:** added `rightPhaseStacks` and `rightPhaseCfg`, which
  embed a second-machine configuration while preserving arbitrary first-stack
  and scratch contents; proved the exact one-step theorem
  `compositionProgram_right_step_preserving_left`, repeated execution theorem
  `compositionProgram_right_run`, and exact `EvalsTo` adapter
  `compositionProgram_right_evalsTo`. Added `rightEntryMachineCfg`, proved
  `rightEntryCfg_eq_rightPhaseCfg`, and exposed
  `compositionProgram_rightEntry_evalsTo` directly at the transfer-produced
  start configuration. All lifted witnesses retain the original second-run
  step count.
- **Files:** `LeanNPHardness/MachineCompositionExecution.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** direct execution-module checking passed; targeted
  execution/audit build passed 1,137 jobs; full `lake build` passed 1,139 jobs;
  and `git diff --check` passed. The Lean-source scan found no `sorry`,
  `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted` remains only in
  the explanatory dependency-boundary comment. All six new public axiom audits
  report only `propext` and `Quot.sound`.
- **Failed approaches/blockers:** the existing `liftRightControlCfg` cannot be
  used after transfer because it replaces every first-machine stack with an
  empty list, whereas `rightEntryCfg` preserves the actual combined stack
  family. A new preserving embedding resolved this semantic mismatch. An
  initial extensionality proof tried the unavailable generated name
  `TM2.Cfg.ext`; structure congruence plus dependent function extensionality
  proved the exact configuration equality. End-to-end computation and the
  polynomial runtime bound remain pending.
- **Useful API discovery:** second-program statements touch only injected
  `Sum.inr` stack indices, so their constructor induction generalizes from
  empty first stacks to arbitrary preserved first stacks. Mathlib's `EvalsTo`
  again carries an exact reusable step count. The Coq comparison still composes
  via `reducesPolyMO_intro` and `red_NPhard`, not a TM2 execution lift.
- **Ending state:** both component phases and the transfer phase now have exact
  repeated execution results under the actual total dispatcher. Generic
  computation correctness and polynomial runtime composition are not claimed.
- **Best next experiment:** combine the first-component `EvalsTo` lift, the
  exact `4 * output.length + 4` transfer theorem, and the new right-entry
  `EvalsTo` lift into one end-to-end execution witness with an explicit summed
  step count. Then isolate the encoded intermediate-output length bound needed
  for the polynomial runtime.

## 2026-08-15 — exact three-phase composition execution

- **Starting commit:** `367ff9dac248488d7a7f454d41c36c0b02a7f6c6`.
- **Goal:** compose the checked first execution, exact transfer, and checked
  second execution into one end-to-end witness with an explicit summed step
  count.
- **Checked increment:** added `transferredContents`, which names the exact
  post-transfer component-stack layout;
  `liftScratch_leftTransferEntryCfg_eq_transferStart`, which connects the
  first-run endpoint to the transfer theorem's accumulator interface; and
  `compositionProgram_complete_run`, which executes all three phases in
  exactly `secondRun.steps + (4 * intermediate.length + 4 +
  firstRun.steps)` steps. Added the packaged exact witness
  `compositionProgram_complete_evalsTo`.
- **Files:** `LeanNPHardness/MachineCompositionExecution.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** direct execution-module checking passed; targeted
  execution/audit build passed 1,137 jobs; full `lake build` passed 1,139
  jobs; and `git diff --check` passed. The Lean-source scan found no `sorry`,
  `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted` remains only
  in the explanatory dependency-boundary comment. The transfer-entry bridge
  audit reports only `propext` and `Quot.sound`; both complete-run declarations
  report `propext`, `Classical.choice`, and `Quot.sound`.
- **Failed approaches/blockers:** an exploratory specialization to mathlib's
  canonical `TM2Outputs` endpoint found a state-normalization mismatch. A
  lifted second-machine `haltList` ends with
  `rightState second.tm.initialState`, while
  `haltList (compositionMachine first second)` requires the composed machine's
  `leftState first.tm.initialState`; these are distinct control-state tags.
  Therefore this increment claims exact three-phase execution to the checked
  right-phase endpoint, not yet canonical composed-machine output. The
  initial composed configuration and transfer stack layouts are otherwise
  compatible. No failed Coq proof route was reused: the comparison development
  still composes only at the `reducesPolyMO_intro` relation layer.
- **Useful API discovery:** nested `Function.iterate_add_apply` rewrites put
  the exact costs in execution order without arithmetic weakening. Naming the
  post-transfer dependent stack family avoids discarding the first component's
  stacks when passing the right-entry witness. A right-statement lift can
  potentially normalize a reached `halt` with a `.load` followed by `.halt`
  inside the same `TM2.stepAux` step, preserving the exact component count.
- **Ending state:** the total dispatcher has one checked witness spanning all
  three phases with the explicit exact sum. Generic `TM2Outputs` correctness
  and the polynomial runtime bound remain pending.
- **Best next experiment:** define and prove a right-component statement lift
  that resets a reached halt to the composed machine's initial control state
  without adding a counted step. After swapping it into the dispatcher and
  updating the right-run endpoint theorem, specialize the complete run to
  canonical `initList`/`haltList`; then isolate the encoded intermediate-output
  length bound required for the polynomial runtime.

## 2026-08-16 — canonical list-output composition correctness

- **Starting commit:** `d867de1e06290dc42d8c38f4134e8eb58a774efa`.
- **Goal:** remove the right-state halt mismatch and specialize the checked
  three-phase execution to mathlib's canonical `TM2Outputs` interface.
- **Checked increment:** added `liftRightThenHaltStmt`,
  `liftRightThenHaltCfg`, and `liftRightThenHalt_stepAux`. A reached
  second-machine halt now loads the composed machine's initial state and halts
  inside the same counted `TM2.stepAux` step. Updated the total dispatcher and
  right-phase execution lift accordingly. Added canonical configuration bridge
  lemmas and `compositionMachine_outputs`, which composes two list-level
  `TM2Outputs` witnesses after applying `middleAlphabetEquiv` to the
  intermediate list.
- **Files:** `LeanNPHardness/MachineControlSimulation.lean`,
  `LeanNPHardness/MachineCompositionProgram.lean`,
  `LeanNPHardness/MachineCompositionExecution.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** direct execution-module checking passed; targeted
  execution/audit build passed 1,137 jobs; full `lake build` passed 1,139
  jobs; and `git diff --check` passed. The Lean-source scan found no `sorry`,
  `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted` remains only in
  the explanatory dependency-boundary comment. `#print axioms` reports
  `propext` and `Quot.sound` for `liftRightThenHalt_stepAux`, and additionally
  `Classical.choice` for `rightPhaseCfg_haltList` and
  `compositionMachine_outputs`.
- **Failed approaches/blockers:** a direct downstream check initially read a
  stale control-simulation `.olean`; rebuilding that dependency exposed the
  new declarations. Initial canonical stack-equality probes left dependent
  `dite` cast goals under plain simplification; explicit inequalities for the
  nested sum indices closed them. No semantic blocker remains for canonical
  list output. Generic function-level correctness and the polynomial runtime
  bound are still pending.
- **Useful API discovery:** `TM2.stepAux` evaluates a `.load` followed by
  `.halt` within one counted step, so canonical state normalization adds no
  runtime overhead. Conditioning `rightPhaseCfg.var` on the underlying label
  preserves right-tagged running states and produces the composed initial state
  only at halt. The Coq comparison still packages polynomial computation via
  `reducesPolyMO_intro` and `polyTimeComputable`; it supplies no proof term for
  this mathlib-specific machine composition.
- **Ending state:** `compositionMachine` now has checked canonical list-level
  composition semantics. The structural `compositionAux` still lacks a
  function-level `TM2Computable` wrapper and a polynomial time witness.
- **Best next experiment:** prove that mapping a canonical middle encoding
  through `first.outputAlphabet.symm` and then `middleAlphabetEquiv` equals
  mapping it through `second.inputAlphabet.symm`. Use that lemma with
  `compositionMachine_outputs` and both components' `outputsFun` witnesses to
  construct function-level computation correctness before isolating the
  intermediate-output length bound needed for the polynomial runtime.

## 2026-08-17 — function-level machine composition correctness

- **Starting commit:** `ed4478c09fa26c1146b648e0ab4d32c08bc1d41b`.
- **Goal:** bridge the two canonical middle-alphabet representations and lift
  the checked list-output composition theorem to mathlib's function-level
  `TM2Computable` interface without making a runtime claim.
- **Checked increment:** added
  `map_outputAlphabet_invFun_middleAlphabetEquiv`, proving that the first
  output-alphabet inverse followed by `middleAlphabetEquiv` is exactly the
  second input-alphabet inverse on encoded lists. Added
  `compositionComputable`, which applies `compositionMachine_outputs` to the
  component `outputsFun` witnesses and bundles the result over
  `compositionAux` as a checked computation of `g ∘ f`.
- **Files:** `LeanNPHardness/MachineCompositionExecution.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** direct execution-module checking passed; targeted
  execution/audit build passed 1,137 jobs; full `lake build` passed 1,139
  jobs; and `git diff --check` passed. The Lean-source scan found no `sorry`,
  `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted` remains only in
  the existing explanatory dependency-boundary comment. `#print axioms`
  reports `propext` and `Quot.sound` for the list-map bridge, and additionally
  `Classical.choice` for `compositionComputable`.
- **Failed approaches/blockers:** the first integrated module check failed
  because the scratch proof had opened `Computability` but the target module
  had not, leaving `FinEncoding` unresolved; opening the namespace fixed the
  elaboration. A first `simpa` for the second-machine witness flattened the
  nested maps with `List.map_map` before the bridge could match; rewriting the
  bridge explicitly and then applying `second.outputsFun` closed the goal.
  Polynomial runtime composition remains blocked on a checked polynomial
  bound for the encoded intermediate-output length.
- **Useful API discovery:** the component `outputsFun` fields already provide
  canonical `TM2Outputs` witnesses, so no new execution induction is needed
  at the function-correctness layer. The Coq library's
  `polyTimeComputable_composition` separately invokes
  `resSizePoly_composition`; it confirms that a result-size polynomial is an
  explicit composition obligation, not evidence that Lean's missing bound is
  already proved. Mathlib exposes no ready `TM2OutputsInTime` output-length
  lemma at the pinned revision.
- **Ending state:** the structural composed machine now has checked canonical
  list semantics and checked function-level `TM2Computable` semantics. Only
  the explicit polynomial time and intermediate-size bounds remain before a
  generic `TM2ComputableInPolyTime` composition constructor can be claimed.
- **Best next experiment:** define a recursive per-statement push bound, prove
  one `TM2.stepAux` increases any stack length by at most that bound, maximize
  it over the finite first-machine labels, and lift the result across an
  `EvalsToInTime` run to bound the intermediate encoded output length.

## 2026-08-18 — polynomial-time encoded-output length bound

- **Starting commit:** `6a40461ad2c84a907d3d3bfd9e0324d30813b1c4`.
- **Goal:** prove the intermediate encoded-output length bound needed before
  the exact three-phase composition runtime can be bounded by a polynomial.
- **Checked increment:** added execution-path `stmtPushBound`, finite-program
  `machinePushBound`, and one-step and exact-run stack-growth theorems through
  `stepAux_stack_length_le` and `run_stack_length_le`. Lifted the result through
  `EvalsTo` and `EvalsToInTime`, then proved
  `outputsInTime_output_length_le` and the headline
  `computableInPolyTime_output_length_le`. The latter bounds encoded result
  length by encoded input length plus `time(input.length)` multiplied by the
  finite machine's constant push bound.
- **Files:** `LeanNPHardness/MachineRuntimeBounds.lean`,
  `LeanNPHardness/Audit.lean`, `LeanNPHardness.lean`, `README.md`,
  `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** direct module checking passed; targeted runtime/audit
  build passed 1,139 jobs; full `lake build` passed 1,141 jobs; and
  `git diff --check` passed. The source scan found no `sorry`, `admit`,
  project-defined `axiom`, or `unsafe`; `proof_wanted` remains only in the
  existing explanatory comment. All four new audited theorems report only
  `propext`, `Classical.choice`, and `Quot.sound`.
- **Failed approaches/blockers:** plain simplification did not reduce dependent
  `Function.update` applications, and the guessed `Function.update_noteq` name
  is absent in this toolchain; the checked proof uses `Function.update_self`
  and `Function.update_of_ne`. Direct elimination of the projected equality
  `tm.k₁ = tm.k₀` failed in the canonical-input length case; a small generic
  `Eq.mpr` length lemma over unconstrained indices handles the dependent cast.
  The remaining blocker is polynomial accounting, not output-size existence.
- **Useful API discovery:** `Finset.univ.sup` and `Finset.le_sup` turn the
  recursive statement bound into a finite machine constant. Mathlib's exact
  `EvalsTo.steps` and `EvalsToInTime.steps_le_m` lift the one-step bound without
  changing its cost model. The comparison Coq library proves
  `polyTimeComputable_composition` through a separate `resSizePoly` result-size
  bound; the new Lean theorem supplies the analogous TM2-level inequality but
  does not import Coq evidence.
- **Ending state:** polynomial-time TM2 computations now have a checked encoded
  output-length bound. Generic polynomial-time machine composition and closed
  reduction composition remain pending.
- **Best next experiment:** define an explicit polynomial evaluating to
  `n + first.time.eval n * machinePushBound first.tm`, prove the second
  polynomial runtime is monotone at the intermediate-length bound, and combine
  both component `outputsFun` bounds with the exact
  `secondRun.steps + (4 * intermediate.length + 4 + firstRun.steps)` execution
  count.

## 2026-08-19 — polynomial-time machine and reduction composition

- **Starting commit:** `020763e0a494befbe2e032580945e31c57c6b6ef`.
- **Goal:** close the generic polynomial runtime bound for the checked
  sequential TM2 construction, then derive closed polynomial many-one
  reduction composition without using mathlib's `proof_wanted` declaration.
- **Checked increment:** added monotonicity of natural-coefficient polynomial
  evaluation, the explicit first-output size polynomial, and a composition
  polynomial evaluating to the second runtime at that size bound plus the
  exact linear transfer cost and first runtime. Added
  `compositionMachine_outputsInTime` and the headline
  `compositionComputableInPolyTime`, then derived
  `PolytimeManyOneReduction.comp`.
- **Files:** `LeanNPHardness/MachineCompositionRuntime.lean`,
  `LeanNPHardness/PolytimeComposition.lean`, `LeanNPHardness/Audit.lean`,
  `LeanNPHardness.lean`, `README.md`, `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** direct runtime-module checking and targeted runtime,
  reduction-composition, and audit builds passed; full `lake build` passed
  1,142 jobs; and `git diff --check` passed. The Lean-source scan found no
  `sorry`, `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted`
  remains only in the explanatory dependency-boundary comment. All six new
  audited declarations report only `propext`, `Classical.choice`, and
  `Quot.sound`.
- **Failed approaches/blockers:** the first output-size polynomial needed an
  explicit `noncomputable` declaration because `Polynomial.X` has no compiler
  implementation. An initially tactic-built lifted second run hid its exact
  step count from reduction, so the checked version constructs `EvalsTo`
  explicitly with `secondRun.steps`. Final arithmetic also required naming the
  equality between mapped private-alphabet length and canonical encoding
  length, and stating polynomial monotonicity with an explicit result type.
  No composition blocker remains.
- **Useful API discovery:** `Polynomial.induction_on'` proves evaluation
  monotonicity over `Polynomial ℕ`; `Polynomial.eval_comp` turns the composed
  runtime into the required nested evaluation. `EvalsToInTime.steps_le_m`
  combines with the prior output-size theorem and the exact three-phase count.
  The completed Coq development confirms the separation between result-size
  and runtime composition but supplies no Lean evidence.
- **Ending state:** Milestone 1's generic machine-composition runtime and
  closed reduction composition are machine-checked, audited, and documented.
- **Best next experiment:** begin Milestone 2 with a minimal encoded decision-
  language API and a deterministic polynomial-time decidability definition,
  keeping positive and negative decision outputs explicit at the encoding
  boundary before proving transport along `PolytimeManyOneReduction.comp`.

## 2026-08-20 — encoded languages and deterministic polynomial time

- **Starting commit:** `527e16c1d0b5616a3e388c907a12added116806a`.
- **Goal:** begin Milestone 2 with an encoded decision-language boundary and a
  deterministic polynomial-time decidability definition whose accepting and
  rejecting outputs are both explicit.
- **Checked increment:** added `EncodedLanguage`, bundling a predicate with the
  `FinEncoding` that fixes its input-size measure; added
  `EncodedLanguage.PolytimeReducesTo`; and added `PolytimeDecider` with exact
  `true`/`false` semantics and a `TM2ComputableInPolyTime` witness over
  mathlib's canonical Boolean encoding. Added the constructive smart
  constructor `PolytimeDecider.ofAcceptsIff`, the class predicate
  `EncodedLanguage.InP`, and `PolytimeDecider.toInP`.
- **Files:** `LeanNPHardness/ComplexityClasses.lean`,
  `LeanNPHardness/Audit.lean`, `LeanNPHardness.lean`, `README.md`,
  `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** direct checking of the new module passed; the targeted
  audit build passed 1,141 jobs; full `lake build` passed 1,143 jobs; and
  `git diff --check` passed. The Lean-source scan found no `sorry`, `admit`,
  project-defined `axiom`, or `unsafe`; `proof_wanted` remains only in the
  existing explanatory comment. All four new audited declarations report only
  `propext` and `Quot.sound`.
- **Failed approaches/blockers:** the first status draft described the new
  constructors as axiom-free, but `#print axioms` showed that their public
  polynomial/TM types inherit `propext` and `Quot.sound`; the status was
  corrected before commit. No Lean proof route failed. Verifier-based NP still
  needs an explicit encoding for paired input/certificate values; pinned
  mathlib exposes no ready `FinEncoding` product constructor.
- **Useful API discovery:** pinned mathlib's
  `Computability.finEncodingBoolBool` makes the decision output a one-symbol
  canonical Boolean encoding. A single accepting-output equivalence
  constructively determines the rejecting-output equivalence by case analysis
  on total `Bool`. The comparison Coq library likewise defines `inP` using a
  total decider and polynomial bound, but its `encodable` product machinery is
  not Lean evidence and was not imported.
- **Ending state:** encoded decision languages and deterministic P are now
  machine-checked, audited, and documented. Verifier-based NP is the earliest
  pending roadmap item.
- **Best next experiment:** define and verify a delimiter-safe finite encoding
  for paired input/certificate values, then use it to state a verifier-based NP
  predicate with a polynomial certificate-length bound and a
  `PolytimeDecider` verifier.

## 2026-08-21 — tagged pair encoding and verifier-based NP

- **Starting commit:** `b28f357bc55b7e822a6585e2cfbe44300872cc09`.
- **Goal:** advance the earliest pending Milestone 2 item by giving
  input/certificate pairs an explicit finite encoding and defining NP through a
  checked polynomial-time verifier with an encoded certificate-size bound.
- **Checked increment:** added `PairEncoding.finEncoding`, whose disjoint-sum
  alphabet separates the two component encodings even when one is empty, and
  proved exact additive length in `finEncoding_encode_length`. Added
  `EncodedLanguage.PolytimeVerifier` with separate soundness, bounded
  completeness, and `TM2ComputableInPolyTime` evidence over the pair encoding;
  added `accepts_iff_exists_certificate`, `InNP`, and `toInNP`.
- **Files:** `LeanNPHardness/PairEncoding.lean`,
  `LeanNPHardness/ComplexityClasses.lean`, `LeanNPHardness/Audit.lean`,
  `LeanNPHardness.lean`, `README.md`, `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** targeted pair-encoding, complexity-class, and audit
  builds passed; full `lake build` passed 1,144 jobs; and `git diff --check`
  passed. The source scan found no `sorry`, `admit`, project-defined `axiom`,
  or `unsafe`; `proof_wanted` remains only in the explanatory dependency
  comment. All new headline audits report only `propext`, `Classical.choice`,
  and `Quot.sound`.
- **Failed approaches/blockers:** the first decoder proof tried to simplify
  the component projections through an append directly, but the recursive
  projection definitions had no append lemmas. Adding checked left/right
  distributivity lemmas made the encoding round trip reduce. An initial status
  draft understated the inherited axioms; the audit output corrected it before
  commit. No verifier-definition blocker remains.
- **Useful API discovery:** a `Sum` of the component alphabets gives a finite,
  delimiter-safe pair alphabet and avoids requiring decidable equality or a
  delimiter search. The exact pair input length is the sum of the input and
  certificate lengths. The Coq comparison likewise separates verifier
  soundness from bounded completeness, but its fixed `term` certificates and
  `encodable` product machinery supply no Lean evidence.
- **Ending state:** verifier-based NP and the generic input/certificate
  encoding are machine-checked, audited, and documented. Closure/transport
  lemmas, NP-hardness, and NP-completeness remain pending.
- **Best next experiment:** prove the first P-to-NP inclusion increment. Start
  with a finite encoding of `Unit`, then isolate a checked TM2 lift that runs a
  decider on the input side of an input/`Unit` pair while ignoring the empty
  certificate, rather than assuming the original machine accepts the changed
  tagged alphabet directly.

## 2026-08-22 — deterministic P is contained in verifier-based NP

- **Starting commit:** `7ede17421d2b7213417187e933dc9e8d8d4fdc96`.
- **Goal:** advance the earliest Milestone 2 closure work with a checked
  inclusion from deterministic polynomial time into verifier-based NP.
- **Checked increment:** added `UnitEncoding.finEncoding` over `Empty`, so the
  unique certificate has encoded length zero. Added
  `MachineAdapters.ignoreUnitCertificate`, which adjusts only the external
  input-alphabet equivalence and reuses a decider's machine, output bridge,
  time polynomial, and execution proof unchanged. Added
  `PolytimeDecider.toUnitVerifier` with constant-zero certificate bound and the
  headline `EncodedLanguage.inP_toInNP`.
- **Files:** `LeanNPHardness/PairEncoding.lean`,
  `LeanNPHardness/ComplexityClasses.lean`, `LeanNPHardness/Audit.lean`,
  `README.md`, `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** targeted pair-encoding and complexity-class builds
  passed; the targeted audit build passed 1,142 jobs; full `lake build` passed
  1,144 jobs; and `git diff --check` passed. The source scan found no `sorry`,
  `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted` remains only in
  the existing explanatory dependency comment. The new audits report only
  `propext`, `Classical.choice`, and `Quot.sound` (the unit encoding itself does
  not use `Classical.choice`).
- **Failed approaches/blockers:** a direct complexity-module check initially
  imported the stale built `PairEncoding` object and could not see the new unit
  encoding; rebuilding the dependency through Lake resolved it. No proof
  blocker remains for P-to-NP inclusion.
- **Useful API discovery:** `Equiv.sumEmpty` identifies the tagged alphabet
  `sourceEncoding.Γ ⊕ Empty` with the original input alphabet. Its inverse
  maps every encoded left symbol back to the decider's existing input bridge,
  so neither a preprocessing machine nor an enlarged time bound is needed.
  The Coq comparison uses the same `Unit`-certificate idea but supplies no Lean
  evidence.
- **Ending state:** P-to-NP inclusion is machine-checked and audited. General
  reduction transport, NP-hardness, and NP-completeness remain pending.
- **Best next experiment:** define encoded NP-hardness and NP-completeness, then
  prove that NP-hardness transports forward along a checked polynomial
  reduction using `PolytimeManyOneReduction.comp`.

## 2026-08-23 — encoded NP-hardness and forward transport

- **Starting commit:** `850af1c4024e585c7fa1893c489028cf90219621`.
- **Goal:** define encoded NP-hardness and NP-completeness, then prove the
  foundational forward hardness-transport theorem using only the checked
  polynomial reduction relation and its closed composition constructor.
- **Checked increment:** added `EncodedLanguage.NPHard`, which quantifies over
  all encoded NP languages and supplies a nonempty checked reduction witness;
  added `EncodedLanguage.NPComplete`; and proved
  `NPHard.of_reduction`, the `NPComplete` projections, and
  `NPComplete.of_reduction`. The latter combines transported source hardness
  with separately proved target membership in NP.
- **Files:** `LeanNPHardness/ComplexityClasses.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** the targeted complexity-class build passed 1,141
  jobs; the targeted audit build passed 1,142 jobs; full `lake build` passed
  1,144 jobs; and `git diff --check` passed. The Lean-source scan found no
  `sorry`, `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted`
  remains only in the existing explanatory dependency comment. All new audits
  report only `propext`, `Classical.choice`, and `Quot.sound`.
- **Failed approaches/blockers:** no Lean proof route failed. A direct
  universal function returning `PolytimeReducesTo` would live in `Type`, not
  `Prop`; wrapping each checked witness in `Nonempty` keeps NP-hardness a
  proposition without choosing a reduction globally. No hardness-transport
  blocker remains.
- **Useful API discovery:** the Saarland Coq library defines `NPhard` by
  universal polynomial reduction from NP and proves `red_NPhard` by reduction
  transitivity. The Lean analogue uses `PolytimeManyOneReduction.comp`; the
  Coq terms are only a decomposition guide and supply no Lean evidence.
- **Ending state:** encoded NP-hardness and NP-completeness are now
  machine-checked, audited, and documented, including forward hardness
  transport and the standard reduction-plus-membership completeness
  constructor. Deterministic and nondeterministic membership transport remain
  pending.
- **Best next experiment:** define a checked pullback constructor for
  `PolytimeDecider` along `PolytimeReducesTo`, compose the reduction map with
  the target Boolean decider using the existing polynomial-time machine
  composition theorem, and derive that reductions preserve membership in P
  backward.

## 2026-08-24 — deterministic P transport along reductions

- **Starting commit:** `e416760763f22b4dba5ef2f6c92b55cd47d7447a`.
- **Goal:** prove that deterministic polynomial-time membership transports
  backward along a checked polynomial-time many-one reduction.
- **Checked increment:** added `PolytimeDecider.pullback`, which decides a
  source input by running the reduction map and then the target Boolean
  decider, with explicit proofs for both Boolean outcomes. Added the headline
  `EncodedLanguage.InP.of_reduction`, which packages this construction as
  backward closure of P under checked reductions.
- **Files:** `LeanNPHardness/ComplexityClasses.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** the targeted complexity-class and audit build passed
  1,142 jobs; full `lake build` passed 1,144 jobs; and `git diff --check`
  passed. The Lean-source scan found no `sorry`, `admit`, project-defined
  `axiom`, or `unsafe`; `proof_wanted` remains only in the existing explanatory
  dependency comment. The two new axiom audits report only `propext`,
  `Classical.choice`, and `Quot.sound`.
- **Failed approaches/blockers:** no Lean proof route failed. The remaining NP
  transport theorem cannot reuse this unary composition directly: its verifier
  consumes an input/certificate pair, so it first needs a checked
  polynomial-time construction for `(input, certificate) ↦
  (reduction.map input, certificate)` under the tagged pair encodings.
- **Useful API discovery:** the existing concrete
  `compositionComputableInPolyTime` theorem directly composes the reduction
  witness with the Boolean decider witness, and `not_congr` transports the
  explicit rejection equivalence. The comparison Coq library's `red_inNP`
  uses the verifier relation `R (f x) certificate`, composes its certificate
  bound with a polynomial output-size bound for `f`, and separately verifies
  the paired computation; this is a decomposition guide, not Lean evidence.
- **Ending state:** backward P transport is machine-checked, audited, and
  documented. Backward NP transport is the remaining Milestone 2 closure item.
- **Best next experiment:** isolate a checked pair-left machine adapter for
  `(input, certificate) ↦ (reduction.map input, certificate)` over
  `PairEncoding.finEncoding`, preserving the certificate symbols and proving
  an explicit polynomial runtime. Then use the reduction computer's checked
  output-size polynomial to compose the target verifier's certificate bound.

## 2026-08-25 — certificate-bound half of NP transport

- **Starting commit:** `744c3b4d001012be016c98f0691468c37ce20b7c`.
- **Goal:** advance backward NP transport by closing the certificate-size
  obligation independently of the still-missing paired verifier-machine
  construction.
- **Checked increment:** added
  `PolytimeVerifier.pullbackCertificateBound`, which composes a target
  verifier's certificate polynomial with the reduction machine's checked
  encoded-output-size polynomial; its exact evaluation theorem; and
  `PolytimeVerifier.pullback_complete`, which transports bounded completeness
  through reduction correctness and the checked machine output-length bound.
- **Files:** `LeanNPHardness/ComplexityClasses.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** targeted complexity-class build passed 1,141 jobs;
  targeted audit build passed 1,142 jobs; full `lake build` passed 1,144 jobs;
  and `git diff --check` passed. The source scan found no `sorry`, `admit`,
  project-defined `axiom`, or `unsafe`; `proof_wanted` remains only in the
  existing explanatory comment. All three new audits report only `propext`,
  `Classical.choice`, and `Quot.sound`.
- **Failed approaches/blockers:** no Lean proof route failed. Full NP
  transport remains blocked on an executable polynomial-time adapter for
  `(input, certificate) ↦ (reduction.map input, certificate)`. Unlike the
  existing `Unit` adapter, an arbitrary certificate alphabet cannot be erased
  through an external alphabet equivalence: the tagged certificate suffix
  must be split from the input, preserved while the reduction machine runs,
  and reassembled after its output.
- **Useful API discovery:**
  `MachineRuntime.computableInPolyTime_output_length_le` supplies exactly the
  intermediate-size inequality, and
  `MachineRuntime.polynomial_eval_mono` lifts it through the target certificate
  polynomial. The Saarland Coq library's `red_inNP` uses the same separation:
  it composes the certificate bound with a result-size polynomial independently
  of its paired verifier computation; those Coq terms were used only as a
  decomposition guide.
- **Ending state:** the semantic bounded-completeness and certificate-size
  half of backward NP transport is machine-checked, audited, and documented.
  `EncodedLanguage.InNP.of_reduction` is not claimed because the paired
  polynomial-time verifier machine is still absent.
- **Best next experiment:** define the first executable phase of the pair-left
  adapter: split the tagged pair input into ordered input and certificate stack
  families using explicit scratch storage, and prove exact whole-list
  execution with a linear step count before lifting the reduction machine.

## 2026-08-26 — executable tagged-pair classification pass

- **Starting commit:** `1c0b1ce11276cbf9fa4af98b1693aec4db6e32ac`.
- **Goal:** begin the missing polynomial-time pair-left adapter with a finite
  executable phase that separates the tagged input and certificate alphabets
  without assuming either alphabet is inhabited.
- **Checked increment:** added finite `PairSplitStackIndex` and
  `PairSplitAction`, the dependent `PairSplitStackAlphabet`, explicit stack and
  configuration constructors, and total `pairSplitProgram`. Proved exact scan
  and push steps, two-step iterations for left, right, and exhaustion cases,
  `pairSplit_whole_list`, its `EvalsTo` packaging, and
  `pairSplit_finEncoding_whole_list`. The complete pass consumes any tagged
  list in `2 * source.length + 2` steps and leaves the two tag projections on
  separate reverse stacks; the canonical specialization produces exactly the
  reversed input and certificate encodings.
- **Files:** `LeanNPHardness/PairMachine.lean`,
  `LeanNPHardness/Audit.lean`, `LeanNPHardness.lean`, `README.md`,
  `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** targeted pair-machine build passed 1,129 jobs;
  targeted pair-machine and audit build passed 1,143 jobs; full `lake build`
  passed 1,145 jobs; and `git diff --check` passed. The Lean-source scan found
  no `sorry`, `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted`
  remains only in the existing explanatory dependency comment. Axiom audits
  report only `propext` and `Quot.sound` for the generic whole-list and
  `EvalsTo` declarations, with `Classical.choice` additionally inherited by
  the canonical `FinEncoding` specialization.
- **Failed approaches/blockers:** the first module check imported only the
  encoding API and therefore could not resolve `Turing`, `TM2`, or `EvalsTo`;
  adding the explicit `Mathlib.Computability.TMComputable` import exposed the
  required machine API. The first scan-step proofs left `List.head?` and
  `List.tail` unreduced after the dependent stack update; a final concrete
  list simplification closed them. The canonical specialization initially did
  not simplify component projections until `PairEncoding.finEncoding` was
  explicitly unfolded. No order-restoration or runtime-packaging claim is
  made yet.
- **Useful API discovery:** carrying `Option (Sum Γ Δ)` in the finite control
  action totalizes the typed push step without `Inhabited Γ` or `Inhabited Δ`.
  The existing `PairEncoding.leftSymbols` and `rightSymbols` lemmas let one
  induction handle arbitrary tag interleavings and specialize cleanly to the
  canonical left-prefix/right-suffix encoding. Rechecking the completed Coq
  `Hardness.v` confirms it composes through relation-level
  `reducesPolyMO_intro` and `red_NPhard`; it supplies no machine-level evidence
  for this Lean adapter.
- **Ending state:** the first executable pair-adapter phase is checked and
  audited, but its component stacks are intentionally reversed. Full backward
  NP transport remains pending on order restoration, reduction-machine
  simulation with the certificate preserved, output reassembly, and a
  polynomial runtime witness.
- **Best next experiment:** extend the pair stack layout with ordered input and
  certificate stacks, then add finite symbol-carrying restoration actions that
  pop each reverse stack and push onto its ordered stack. Prove exact
  whole-list restoration and its linear step count before injecting the
  reduction machine.

## 2026-08-27 — executable tagged-pair order restoration

- **Starting commit:** `9ee16bb006e04c1ac049f2a67bff5bb5ce1e6c10`.
- **Goal:** implement the next pair-left adapter phase as a finite machine that
  restores the classified input and certificate stacks to canonical order,
  while keeping reduction-machine integration and runtime packaging separate.
- **Checked increment:** added finite `PairRestoreStackIndex` and
  `PairRestoreAction`, the dependent `PairRestoreStackAlphabet`, explicit
  four-stack configurations, and total `pairRestoreProgram`. Proved exact
  scan/push iterations, `pairRestore_left_whole_list`,
  `pairRestore_right_whole_list`, the combined `pairRestore_whole_list`, its
  `EvalsTo` packaging, and `pairRestore_finEncoding_whole_list`. The combined
  phase restores both component orders in exactly
  `2 * left.length + 2 * right.length + 4` steps.
- **Files:** `LeanNPHardness/PairMachine.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** targeted pair-machine build passed 1,129 jobs;
  targeted audit build passed 1,143 jobs; full `lake build` passed 1,145 jobs;
  and `git diff --check` passed. The source scan found no `sorry`, `admit`,
  project-defined `axiom`, or `unsafe`; `proof_wanted` remains only in the
  existing explanatory comment. All three new headline audits report only
  `propext` and `Quot.sound`.
- **Failed approaches/blockers:** the first combined whole-list proof could
  not rewrite the right-phase theorem because the left-phase endpoint retained
  the syntactic accumulator `leftReverse.reverse ++ []`. Normalizing both
  phase results with typed `simpa` intermediates made the exact configurations
  match. Classification and restoration still use separate stack/control
  layouts, so they are checked phases but not yet one executable adapter.
- **Useful API discovery:** the two-step symbol-carrying pattern works for both
  component alphabets with a shared `Option (Sum Γ Δ)` control state and no
  `Inhabited` assumptions. Writing the total step count as right-phase cost
  plus left-phase cost aligns `Function.iterate_add_apply` with execution
  order. The completed Coq `Hardness.v` still provides only relation-level
  reduction construction and no machine-stack restoration evidence.
- **Ending state:** tagged-pair classification and canonical order restoration
  are separately executable, machine-checked, audited, and documented. Full
  backward NP transport remains pending on integrating these phases, running
  the reduction machine while preserving the ordered certificate, reassembling
  the output pair, and packaging a polynomial runtime.
- **Best next experiment:** introduce one finite five-stack adapter layout and
  lift `pairSplitProgram` and `pairRestoreProgram` into it under a total phase
  dispatcher. Prove exact classification-to-restoration execution before
  injecting the reduction machine.

## 2026-08-28 — integrated tagged-pair preprocessing dispatcher

- **Starting commit:** `db130fb7041f0035355783c2b24569838a1fe27f`.
- **Goal:** integrate tagged classification and order restoration under one
  finite control and stack layout, without yet claiming the reduction-machine
  or polynomial-runtime parts of backward NP transport.
- **Checked increment:** added `PairAdapterStackIndex`,
  `PairAdapterStackAlphabet`, finite phase-tagged `PairAdapterLabel`, explicit
  five-stack configurations, and total `pairAdapterProgram`. Proved both
  component phases in the shared layout, the split-to-restore transition,
  `pairAdapter_whole_list`, its `EvalsTo` packaging, and
  `pairAdapter_finEncoding_whole_list`. The integrated run classifies an
  arbitrary tagged source and restores both projections in exactly
  `4 * source.length + 7` steps. Added the projection-length partition lemma
  used by that exact cost proof.
- **Files:** `LeanNPHardness/PairAdapter.lean`,
  `LeanNPHardness/PairEncoding.lean`, `LeanNPHardness/Audit.lean`,
  `LeanNPHardness.lean`, `README.md`, `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** targeted pair-adapter build passed 1,130 jobs;
  targeted audit build passed 1,144 jobs; full `lake build` passed 1,146 jobs;
  and `git diff --check` passed. The Lean-source scan found no `sorry`,
  `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted` remains only
  in the existing explanatory dependency comment. The generic integrated run
  and `EvalsTo` declarations use only `propext` and `Quot.sound`; the canonical
  `FinEncoding` specialization additionally uses `Classical.choice`.
- **Failed approaches/blockers:** the first proof of the tag-projection length
  partition left reassociation goals after simplification; case splitting plus
  `omega` closed the exact arithmetic. No machine proof route failed. The new
  dispatcher deliberately stops after preprocessing: it is not yet packaged
  as the pair-left reduction adapter and makes no polynomial-time claim.
- **Useful API discovery:** the existing two-step symbol-carrying loops port
  directly to one dependent five-stack family. `Function.iterate_add_apply`
  composes the exact split, one-step phase transition, and restore runs, while
  the projection-length partition reduces their combined cost to `4 * n + 7`.
  Rechecking the Saarland Coq library's `red_inNP` confirmed that it separately
  composes verifier computation and result-size/certificate bounds; it does
  not provide machine-stack evidence for this Lean adapter.
- **Ending state:** classification and order restoration now form one
  executable, checked, audited preprocessing program. Backward NP transport
  still needs the reduction-machine run with the ordered certificate
  preserved, output/certificate reassembly, and a polynomial runtime witness.
- **Best next experiment:** extend the shared layout with the reduction
  machine's stacks. Reuse the emptied left reverse stack as scratch to move the
  ordered input through `inputAlphabet.symm` into the reduction machine's
  input stack without reversing it, then prove a one-step lift of the
  reduction program that preserves the ordered certificate stack.

## 2026-08-29 — certificate-preserving reduction-machine stack lift

- **Starting commit:** `aff35e5959c5d4a8e3cc120009323f113ddc9ffd`.
- **Goal:** extend the integrated pair-preprocessing layout with the reduction
  machine's private stacks and prove that a reduction step leaves the restored
  certificate and all other preprocessing stacks unchanged.
- **Checked increment:** added finite `PairReductionStackIndex` and dependent
  `PairReductionStackAlphabet`, the arbitrary-content embedding
  `pairReductionStacks`, its machine-stack update theorem, exact statement and
  configuration lifts, and `liftReduction_stepAux` and `liftReduction_step`.
  The one-step theorem commutes lifted and original execution with the same
  five-stack `adapterContents` parameter on both sides, explicitly preserving
  the ordered certificate during reduction execution.
- **Files:** `LeanNPHardness/PairReduction.lean`,
  `LeanNPHardness/Audit.lean`, `LeanNPHardness.lean`, `README.md`,
  `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** standalone module check passed; targeted
  pair-reduction and audit build passed 1,145 jobs; full `lake build` passed
  1,147 jobs; and `git diff --check` passed. The Lean-source scan found no
  `sorry`, `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted`
  remains only in the existing explanatory dependency comment. Both new
  headline audits report only `propext` and `Quot.sound`.
- **Failed approaches/blockers:** no Lean proof route failed. The combined
  layout does not yet execute the ordered-input transfer or redirect a reached
  reduction halt, so it is not yet a total pair-left adapter and makes no
  polynomial-runtime claim.
- **Useful API discovery:** a dependent disjoint-sum stack family supports a
  direct reduction-statement lift; proving that private-stack updates commute
  with this embedding is sufficient for exact induction over every `TM2.Stmt`
  constructor. The completed Coq development and its complexity-library use
  remain relation-level decomposition guides and supply no corresponding
  machine-stack evidence.
- **Ending state:** the reduction machine can now be simulated one checked step
  at a time in a finite layout that retains the restored input, certificate,
  and scratch stacks verbatim. Backward NP transport remains pending on the
  input transfer, repeated reduction execution with halt redirection,
  output/certificate reassembly, and polynomial-time packaging.
- **Best next experiment:** add finite pop/push transfer actions in the new
  layout. First reverse `leftOrdered` onto the emptied `leftReverse` stack,
  then pop that scratch stack through `computer.inputAlphabet.symm` onto the
  reduction input stack, proving exact order preservation and a linear step
  count before integrating total phase control.

## 2026-08-30 — exact ordered-input transfer into the reduction machine

- **Starting commit:** `3718fe5a90615ed99c04a406427efcc3c0238080`.
- **Goal:** implement the order-preserving transfer from the restored left
  input stack into the reduction machine's private input stack, while retaining
  the certificate and deferring total adapter integration.
- **Checked increment:** added the adapter-side combined-stack update lemma,
  finite `PairInputTransferLabel`, explicit transfer configurations, and the
  total standalone `pairInputTransferProgram`. Proved exact reverse and fill
  iterations, `pairInputTransfer_reverse_whole_list`,
  `pairInputTransfer_fill_whole_list`, and the headline
  `pairInputTransfer_whole_list`. Starting with empty left scratch, the
  two-phase run converts the restored input through
  `computer.inputAlphabet.symm` into canonical private-machine order in exactly
  `4 * input.length + 4` steps while preserving the ordered certificate and all
  other stacks.
- **Files:** `LeanNPHardness/PairReduction.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** standalone module check passed; targeted
  pair-reduction and audit build passed 1,145 jobs; full `lake build` passed
  1,147 jobs; and `git diff --check` passed. The Lean-source scan found no
  `sorry`, `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted`
  remains only in the existing explanatory dependency comment. The adapter
  update and reverse whole-list audits use only `propext` and `Quot.sound`;
  the fill and complete transfer audits additionally use `Classical.choice`.
- **Failed approaches/blockers:** the first complete-run proof left the final
  linear step-count equality after `simp`; adding `omega` closed that isolated
  arithmetic goal. No unresolved Lean proof blocker remains in this increment.
  The comparison Coq development still supplies relation-level decomposition,
  not machine-stack evidence for this mathlib-specific transfer.
- **Useful API discovery:** a symmetric
  `pairReductionStacks_adapter_update` lemma lets the same dependent combined
  layout support both preprocessing-stack and private-machine updates. The
  existing two-step symbol-carrying pattern composes cleanly through
  `Function.iterate_add_apply`; reversing onto scratch and then pushing from
  scratch simplifies to `input.map computer.inputAlphabet.symm` in original
  order.
- **Ending state:** pair preprocessing, exact ordered-input transfer, and
  certificate-preserving one-step reduction simulation are separately checked
  and audited. They are not yet one total pair-left machine, and no polynomial
  runtime or output/certificate reassembly is claimed.
- **Best next experiment:** introduce one finite phase-tagged control type over
  the extended stack layout, lift the existing pair preprocessing program,
  dispatch the checked input-transfer actions, and redirect the transfer's
  `done` endpoint into the reduction machine's declared initial configuration.
  Prove the combined preprocessing-plus-transfer execution before adding the
  repeated reduction run or output reassembly.

## 2026-08-31 — exact preprocessing lift over reduction stacks

- **Starting commit:** `bbda24607069652e00e54541387e01505f6411df`.
- **Goal:** move the already-checked tagged-pair preprocessing program onto the
  extended pair/reduction stack family while proving that all private reduction
  stacks are preserved, before adding shared phase control.
- **Checked increment:** added `liftPairAdapterStmt`,
  `liftPairAdapterCfg`, and `liftPairAdapterProgram`; exact statement and
  one-step simulations; the generic same-cost finite-run theorem
  `liftPairAdapter_run`; and `liftPairAdapter_whole_list`. The complete
  preprocessing execution now runs over `PairReductionStackAlphabet` in the
  original `4 * source.length + 7` steps and retains arbitrary contents on
  every private reduction-machine stack.
- **Files:** `LeanNPHardness/PairReductionProgram.lean`, root imports,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** standalone module checking passed; targeted
  pair-reduction-program and audit build passed 1,146 jobs; full `lake build`
  passed 1,148 jobs; and `git diff --check` passed. The source scan found no
  `sorry`, `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted`
  remains only in the existing explanatory comment. All four new axiom audits
  report only `propext` and `Quot.sound`.
- **Failed approaches/blockers:** Lean could not infer the certificate alphabet
  in a locally inferred `Option.map` embedding used by the generic run proof;
  giving the embedding its full source and target configuration types resolved
  the ambiguity. No semantic blocker remains for the stack lift. The phase
  endpoints still use separate label and state types, so no combined dispatcher
  or polynomial-time adapter is claimed.
- **Useful API discovery:** `Function.Semiconj.iterate_right` lifts the exact
  one-step commuting square to every finite iteration without reproving the
  preprocessing loop. The adapter-side dependent update theorem is sufficient
  to show that every preprocessing statement leaves private machine stacks
  untouched. The completed Coq `Hardness.v` remains a relation-level
  decomposition guide and supplies no machine-stack proof for this Lean API.
- **Ending state:** preprocessing and ordered-input transfer now both execute
  on the same extended stack family, and the reduction program has a separate
  checked one-step lift preserving the ordered certificate. Their control
  endpoints are not yet connected.
- **Best next experiment:** define finite phase-tagged labels and state for one
  total extended-layout dispatcher. Redirect preprocessing `restore.done` to
  `PairInputTransferLabel.reverseScan`, redirect transfer `done` to the
  reduction machine's initial state and `main` label, and prove the combined
  preprocessing-plus-transfer exact run before lifting repeated reduction
  execution.

## 2026-09-01 — total preprocessing-to-reduction dispatcher

- **Starting commit:** `fb9798fc8fe959c3aea8981520c56ef593b4f875`.
- **Goal:** connect the checked extended-layout preprocessing and ordered-input
  transfer phases under one finite total dispatcher and enter the reduction
  machine's declared initial control.
- **Checked increment:** added finite `PairReductionControlLabel` and
  `PairReductionControlState`, phase-specific statement/configuration lifts,
  and total `pairReductionProgram`. Proved exact statement and live-step
  simulations for preprocessing, transfer, and reduction control; generic
  finite-run lifts for the first two phases; checked boundary steps; and the
  headline `pairReductionProgram_preprocess_transfer_whole_list`. The combined
  run takes exactly
  `4 * source.length + 4 * (PairEncoding.leftSymbols source).length + 13`
  steps, puts the left projection onto the private reduction input stack in
  order, preserves the right projection on the ordered certificate stack, and
  reaches `computer.tm.main` with `computer.tm.initialState`.
- **Files:** `LeanNPHardness/PairReductionProgram.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** standalone module checking passed; targeted
  pair-reduction-program and audit build passed 1,146 jobs; full `lake build`
  passed 1,148 jobs; and `git diff --check` passed. The Lean-source scan found
  no `sorry`, `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted`
  remains only in the existing explanatory dependency comment. The three
  statement simulations and two finite-run lifts use only `propext` and
  `Quot.sound`; the combined headline additionally inherits
  `Classical.choice`.
- **Failed approaches/blockers:** the first typecheck applied the implicit
  certificate alphabet as an explicit argument to the new control aliases;
  named `(Δ := Δ)` arguments fixed the ambiguity. Transfer `goto` was not
  definitionally equal because its endpoint embedding branches on the reached
  label; explicitly simplifying the `some` case closed it. The first exact-run
  induction used `Function.iterate_succ_apply'`, which exposes the last rather
  than first transition; switching to `Function.iterate_succ_apply` aligned the
  induction with `TM2.step`. Finally, unrestricted rewriting with
  `Function.iterate_add_apply` split an inner arithmetic subterm; supplying its
  step-count arguments explicitly selected the three intended phase joins.
- **Useful API discovery:** `TM2.step` returns `some (stepAux ...)` even when a
  statement reaches `.halt`; the resulting configuration has label `none`.
  A configuration lift can therefore translate that reached halt into the
  next phase's live control in the same counted step. Sharing
  `Option (Sum Γ₀ Δ)` between preprocessing and transfer also makes their
  `none` boundary state definitionally identical. Rechecking the comparison
  Coq library's `red_inNP` confirmed its higher-level proof separately composes
  verifier computation and the reduction result-size/certificate polynomial;
  it does not expose the machine-level pair-stack dispatcher required here.
- **Ending state:** tagged-pair preprocessing and ordered-input transfer now
  execute under one finite dispatcher and reach the reduction machine's
  initial control with the certificate retained. Repeated reduction execution,
  reduced-output/certificate reassembly, and polynomial-time packaging remain
  pending, so backward NP transport is not complete.
- **Best next experiment:** lift an arbitrary exact finite reduction-machine
  run under `pairReductionProgram_machine_step`, preserving the five adapter
  stacks. Then add an output-transfer phase that converts the private reduction
  output into the tagged left component while appending the preserved ordered
  certificate.

## 2026-09-02 — exact reduction execution under total dispatcher

- **Starting commit:** `e80f20bdc5f5238a504ac28927cebc69b8b957d9`.
- **Goal:** lift arbitrary exact reduction-machine execution through the total
  pair dispatcher while making preservation of all five adapter stacks,
  especially the ordered certificate, explicit.
- **Checked increment:** proved
  `pairReductionProgram_machine_step_preserving_adapter` and
  `pairReductionProgram_machine_run`, then packaged the unchanged step count as
  `pairReductionProgram_machine_evalsTo`. The fixed `adapterContents` parameter
  is retained across every simulated step and at the final configuration.
- **Files:** `LeanNPHardness/PairReductionProgram.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** standalone module checking passed; targeted
  pair-reduction-program and audit build passed 1,146 jobs; full `lake build`
  passed 1,148 jobs; and `git diff --check` passed. The Lean-source scan found
  no `sorry`, `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted`
  remains only in the existing explanatory dependency comment. All three new
  declarations depend only on `propext` and `Quot.sound`.
- **Failed approaches/blockers:** directly rewriting with
  `pairReductionProgram_machine_step` did not match the nested
  `liftReductionCfg` representation. Exposing its `pairReductionStacks`
  contents and unfolding `liftReductionProgram` allowed the existing
  `liftReduction_stepAux` theorem to close the composed one-step simulation.
  No unresolved Lean proof blocker remains in this increment.
- **Useful API discovery:** composing the machine-stack lift with the
  total-control lift gives a direct `Option.map` commuting square. Induction
  using `Function.iterate_succ_apply` then transports exact executions without
  changing their step count; the existing bind-on-`none` lemma excludes an
  impossible prematurely halted source run.
- **Ending state:** preprocessing, ordered-input transfer, and arbitrary exact
  reduction execution now share one finite dispatcher and preserve the
  certificate throughout. Reduced-output/certificate reassembly and the
  complete polynomial runtime remain pending, so backward NP transport is not
  complete.
- **Best next experiment:** add a finite output-transfer phase that drains the
  reduction machine's private output stack through
  `computer.outputAlphabet`, emits tagged left symbols in canonical order,
  appends the preserved ordered certificate as tagged right symbols, and prove
  its exact linear cost before polynomial-time packaging.

## 2026-09-03 — exact standalone output and certificate reassembly

- **Starting commit:** `c262973e844d7f3d3292816adc30af18276ac185`.
- **Goal:** implement the finite output-transfer phase needed after a checked
  reduction run, keeping integration with the existing total dispatcher and
  polynomial-time packaging separate.
- **Checked increment:** added `PairOutputStackIndex` and
  `PairOutputStackAlphabet`, extending the working layout with a `Γ₁` reversal
  stack and a tagged `Sum Γ₁ Δ` result stack. Added the finite four-loop
  `pairOutputTransferProgram` and exact whole-list theorems for certificate
  reversal/fill and reduced-output reversal/fill. The headline
  `pairOutputTransfer_whole_list` empties the private reduction output and
  preserved ordered certificate, constructs the canonical tagged pair in
  exactly `4 * privateOutput.length + 4 * certificate.length + 8` steps, and
  preserves every unrelated stack.
- **Files:** `LeanNPHardness/PairOutputTransfer.lean`, root imports,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** standalone module checking passed; targeted
  output-transfer and audit build passed 1,147 jobs; full `lake build` passed
  1,149 jobs; and `git diff --check` passed. The Lean-source scan found no
  `sorry`, `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted`
  remains only in the existing explanatory dependency comment. The headline
  theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- **Failed approaches/blockers:** the first structural update proofs left
  dependent `Function.update` goals at the other new stack constructor;
  supplying explicit injected-index disequalities closed them. After each
  first pop step, the newly exposed second `stepAux` had to be unfolded before
  the stack-update theorem matched. The final four-phase composition also
  needed typed intermediate equalities to normalize reversed mapped lists
  before the next exact run could rewrite. No unresolved proof blocker remains
  in the standalone program.
- **Useful API discovery:** the existing tagged source stack cannot also be
  the result stack because it has alphabet `Sum Γ₀ Δ`, whereas reduction
  output requires `Sum Γ₁ Δ`; a separate result stack is required when the
  input and output alphabets differ. Building the certificate first and then
  prepending the twice-reversed reduced output yields exactly the pair
  encoding order without identifying private machine symbols with canonical
  output symbols. The completed Coq development still packages this closure
  at the relation level and supplies no machine-stack reassembly proof.
- **Ending state:** standalone output/certificate reassembly is executable,
  machine-checked, documented, and audited. It is not yet connected to the
  preprocessing/reduction dispatcher and has no polynomial-time machine
  wrapper, so backward NP transport remains pending.
- **Best next experiment:** lift `pairReductionProgram` unchanged over
  `PairOutputStackAlphabet`, preserving the two new output stacks, then replace
  its reached reduction halt with the `certificateReverseScan` entry and prove
  the exact boundary step before composing the complete run.

## 2026-09-04 — total reduction-to-output dispatcher

- **Starting commit:** `863291d64ba4f3da798d4232514e98b9933917ea`.
- **Goal:** lift the checked pair/reduction dispatcher onto the output-extended
  stack layout, redirect its reached halt into certificate reassembly, and
  retain exact phase step counts.
- **Checked increment:** added finite `PairReductionOutputControlLabel` and
  `PairReductionOutputControlState`, the total
  `pairReductionOutputProgram`, exact statement/configuration lifts for both
  constituent programs, and their one-step and arbitrary finite-run
  simulations. `pairReductionOutputProgram_halt_to_output` proves that an old
  dispatcher step reaching halt enters `certificateReverseScan` in the same
  counted step while preserving both output-only stacks.
- **Files:** `LeanNPHardness/PairReductionOutputProgram.lean`, root imports,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** standalone module checking passed; targeted
  dispatcher/audit build passed 1,148 jobs; full `lake build` passed 1,150
  jobs; and `git diff --check` passed. The source scan found no `sorry`,
  `admit`, project-defined `axiom`, or `unsafe`; `proof_wanted` remains only in
  the existing explanatory dependency comment. All five new public audits
  report only `propext` and `Quot.sound`.
- **Failed approaches/blockers:** no Lean proof route failed. The complete
  composed execution, finite machine wrapper, canonical-output theorem, and
  polynomial runtime remain deliberately unclaimed. The pinned Coq library
  was not available through the global opam configuration, so its exact
  `red_inNP` source was inspected from a temporary checkout at the repository's
  pinned commit instead.
- **Useful API discovery:** a disjoint combined state can totalize both phase
  programs without new inhabitance assumptions by using their existing
  canonical empty/initial states only on unreachable opposite branches.
  `TM2.stepAux` executes the halt replacement's `load` and `goto` inside one
  machine step, so no extra boundary cost is introduced. The pinned Coq
  `red_inNP` proof confirms the same high-level decomposition into paired
  verifier computation and a separately composed certificate/output-size
  bound, but supplies no mathlib `TM2` dispatcher evidence.
- **Ending state:** preprocessing, ordered-input transfer, arbitrary reduction
  execution, and output reassembly now share one finite total dispatcher with
  exact run lifts and a checked halt-to-reassembly boundary. Backward NP
  transport still lacks the composed end-to-end execution/output theorem and
  polynomial-time machine packaging.
- **Best next experiment:** specialize the two generic run lifts to the
  existing reduction execution and `pairOutputTransfer_whole_list`, compose
  them into one exact end-to-end run with an explicit summed cost, then expose
  the finite input/result stacks before deriving the polynomial runtime.

## 2026-09-05 — exact end-to-end pair-left execution

- **Starting commit:** `f0c5f6d75b7059349ba95744a8320f832110fed1`.
- **Goal:** compose the checked preprocessing/input-transfer run, an arbitrary
  exact reduction-machine execution, and checked output/certificate reassembly
  under the total dispatcher without hiding any phase cost.
- **Checked increment:** proved
  `pairReductionOutputProgram_complete_run` and packaged it as
  `pairReductionOutputProgram_complete_evalsTo`. Given a supplied exact
  reduction run, the combined dispatcher now starts from an arbitrary tagged
  source, preserves its right projection, and finishes with
  `(privateOutput.map outputAlphabet).map Sum.inl ++ certificate.map Sum.inr`.
  Its step count is the sum of the exact reassembly cost, the supplied
  reduction witness, and the exact preprocessing/input-transfer cost; the
  already-counted reduction halt requires no extra bridge step.
- **Files:** `LeanNPHardness/PairReductionOutputProgram.lean`,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this
  journal.
- **Successful checks:** standalone module checking passed; targeted module
  and audit build passed 1,148 jobs; full `lake build` passed 1,150 jobs; and
  `git diff --check` passed. The Lean-source scan found no `sorry`, `admit`,
  project-defined `axiom`, or `unsafe`; `proof_wanted` remains only in the
  existing explanatory dependency comment. Both new declarations depend only
  on `propext`, `Classical.choice`, and `Quot.sound`.
- **Failed approaches/blockers:** no Lean proof route failed and no proof
  blocker remains in this increment. The first direct standalone audit saw
  unknown new constants because the root module still referenced the previous
  compiled object; building `LeanNPHardness.PairReductionOutputProgram` before
  `LeanNPHardness.Audit` refreshed the import and the audit then passed.
- **Useful API discovery:** the halted reduction embedding and the standalone
  reassembly entry are definitionally equal after unfolding their configuration
  lifts: the reached `none` label selects `certificateReverseScan`, discards the
  obsolete reduction state, and preserves the complete stack family. This lets
  the exact phase runs compose with `Function.iterate_add_apply` and no new
  boundary lemma or step.
- **Ending state:** the pair-left adapter has a checked exact end-to-end
  execution theorem and canonical tagged result stack. Backward NP transport
  remains pending because the combined finite machine, canonical `initList` /
  `haltList` equalities, and polynomial runtime package are not yet proved.
- **Best next experiment:** define the finite combined machine around
  `pairReductionOutputProgram`, prove its canonical input configuration is the
  theorem's start and its designated output stack is the theorem's tagged
  result, then package a list-level output theorem before bounding its runtime.

## 2026-09-06 — canonical pair-left finite machine and output witness

- **Starting commit:** `be2e978b974bb7b80a62537f4c7090457691e01d`;
  clean `main`, with fetched upstream unchanged.
- **Goal:** expose the checked pair-left dispatcher as a finite machine and
  prove canonical list-output correctness before polynomial-time packaging.
- **Checked increment:** added `pairReductionMachine`, `pairReductionAux`,
  `pairReductionMachine_initList`, `pairReductionMachine_done_step`,
  `pairReductionMachine_outputs`, and `pairReductionMachine_outputs_steps`.
  The output witness ends with only the tagged result stack populated and the
  initial control state restored. Its exact cost is
  `reductionRun.steps + 8 * source.length + 4 * privateOutput.length + 22`.
  Updated the output-control statement/configuration lifts so a reached final
  halt resets the state inside its counted step; all existing simulation and
  complete-execution proofs still check.
- **Files:** new `LeanNPHardness/PairReductionMachine.lean`,
  `LeanNPHardness/PairReductionOutputProgram.lean`, root imports, the audit,
  README, theorem status, and this journal.
- **Successful checks:** standalone module checking passed; targeted machine
  and audit build passed 1,149 jobs; full `lake build` passed 1,151 jobs; and
  `git diff --check` passed. The source scan found no `sorry`, `admit`,
  project-defined `axiom`, or `unsafe`; the only `proof_wanted` occurrence is
  the existing explanatory comment. All six new public audits report only
  `propext`, `Classical.choice`, and `Quot.sound`.
- **Failed approaches/blockers:** ordinary simplification left impossible
  dependent stack-index equalities; unfolding both stack-index aliases let
  simplification close them. Direct simplification did not identify canonical
  `initList`/`haltList` stack functions with partially applied
  `Function.update`; pointwise configuration equalities resolved that boundary.
  Rewriting the completed run under the last-step application failed to match;
  applying `congrArg` to the execution equality composed it successfully. No
  unresolved proof blocker remains in this increment.
- **Useful API discovery:** the earlier complete run ends at the live `.done`
  label, so canonical `TM2Outputs` requires one additional halt step. Its
  required state reset can be a `load` followed by `halt` within that step.
  Keeping the converted reduction witness's original `steps` field explicit
  makes the exact overhead theorem reduce directly. Read the completed Coq
  `Hardness.v` and installed complexity library's `red_inNP`: its paired
  computation and separate certificate-size transport remain the design
  baseline, with no Coq evidence imported into Lean.
- **Ending state:** the finite pair-left machine has checked canonical output
  and exact step accounting. Function-level computation, polynomial runtime,
  and backward NP transport remain pending.
- **Best next experiment:** specialize the list-output theorem to a
  `TM2Computable` witness for `(a, c) ↦ (f a, c)`, then bound the exact cost by
  `T(N) + 8 * N + 4 * S(N) + 22`, using the reduction time/output-size
  polynomials and the full tagged input length `N`.

## 2026-09-07 — polynomial-time pair-left computation

- **Starting commit:** `3852bc43c125d8f1005662496b6feefd57a00a66`;
  clean `main`, with fetched upstream unchanged.
- **Goal:** specialize the canonical pair-left machine to function-level
  computation and bound its exact cost by a polynomial in the full tagged
  input length, independently of verifier/certificate-bound transport.
- **Checked increment:** added `pairReductionComputable` and
  `pairReductionComputable_outputs_steps`, preserving the original reduction
  witness's step count at the encoding boundary. Added the explicit
  `pairReductionTimePolynomial`, its evaluation theorem, and headline
  `pairReductionComputableInPolyTime`. The machine computes
  `(a, c) ↦ (f a, c)` under `PairEncoding.finEncoding` within
  `T(N) + 8 * N + 4 * S(N) + 22` steps, where `N` is the full input/certificate
  encoding length and `S` is the existing checked reduction output-size
  polynomial. It assumes no certificate-length bound.
- **Files:** new `LeanNPHardness/PairReductionComputable.lean`, root imports,
  `LeanNPHardness/Audit.lean`, `README.md`, `THEOREM_STATUS.md`, and this journal.
- **Successful checks:** standalone function-level module checking passed;
  targeted module/audit build passed 1,150 jobs; full `lake build` passed
  1,152 jobs; and `git diff --check` passed. The Lean-source scan found no
  `sorry`, `admit`, project-defined `axiom`, or `unsafe`; the only
  `proof_wanted` occurrence is the existing explanatory comment. All five new
  public audits report only `propext`, `Classical.choice`, and `Quot.sound`.
- **Failed approaches/blockers:** using `simpa` to cast the entire reduction
  output witness left `(cast ... witness).steps = witness.steps` unresolved.
  Constructing its `steps` explicitly and simplifying only `evals_in_steps`
  removed that obstruction. Inferred polynomial-monotonicity facts retained
  lambda applications that `omega` treated as different atoms from direct
  polynomial evaluations; explicitly typing both inequalities fixed the
  arithmetic, following the earlier composition-runtime pattern. No unresolved
  proof blocker remains in this increment.
- **Useful API discovery:** the exact function-level step equality lets the
  polynomial witness reuse the same `outputsFun` execution without a second
  simulation. Monotonicity of both natural-coefficient polynomials lifts the
  reduction's input-only bounds to the entire tagged input length. Rechecked
  `phd-thesis-coq/theories/Hardness.v` and `red_inNP` in the temporary Coq
  library checkout at pinned commit
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8`; paired verifier computation and
  certificate-size transport remain separate, with no Coq proof terms used as
  Lean evidence.
- **Ending state:** the pair-left adapter now has checked function semantics,
  exact step accounting, and a polynomial-time witness. Backward NP transport
  remains pending until the target verifier and certificate-bound result are
  assembled into a source verifier.
- **Best next experiment:** define `PolytimeVerifier.pullback` by composing
  `pairReductionComputableInPolyTime` with the target verifier using
  `compositionComputableInPolyTime`, reuse `pullback_complete`, transport
  soundness through reduction correctness, and derive
  `EncodedLanguage.InNP.of_reduction`.

## 2026-09-08 — backward NP transport along checked reductions

- **Starting commit:** `fb7ca30caecc88ffacea9a91fc292ee35b54fdd7`;
  clean `main`, with fetched upstream unchanged.
- **Goal:** assemble the checked pair-left machine and certificate-bound
  transport into a source verifier and prove backward NP membership transport.
- **Checked increment:** added `PolytimeVerifier.pullback` in the new
  `VerifierTransport.lean` module. Its machine composes
  `pairReductionComputableInPolyTime` with the target verifier through
  `compositionComputableInPolyTime`; soundness uses reduction correctness and
  bounded completeness reuses `pullback_complete`. Added `pullback_verify` and
  `pullback_certificateEncoding` to expose the preserved certificate interface,
  and headline `EncodedLanguage.InNP.of_reduction`.
- **Files:** new `LeanNPHardness/VerifierTransport.lean`, root imports,
  `LeanNPHardness/Audit.lean`, the certificate-bound docstring in
  `LeanNPHardness/ComplexityClasses.lean`, README, theorem status, and this
  journal.
- **Successful checks:** standalone module checking passed; targeted module
  and audit build passed 1,151 jobs; full `lake build` passed 1,153 jobs; and
  `git diff --check` passed. The Lean-source scan found no `sorry`, `admit`,
  project-defined `axiom`, or `unsafe`; the only `proof_wanted` occurrence
  remains the existing explanatory comment. All four new public audits report
  only `propext`, `Classical.choice`, and `Quot.sound`.
- **Failed approaches/blockers:** no Lean proof route failed and no unresolved
  blocker remains in this increment.
- **Useful API discovery:** one `Classical.choice reduction.polytime` supplies
  the same reduction witness to both the composed certificate bound and the
  paired computation. The sequential composition function matches the pulled
  back Boolean verifier definitionally, so no encoding cast or new machine
  simulation is required. Consulted the completed Coq `Hardness.v` and the
  installed complexity library's `Complexity/NP.v:217` (`red_inNP`): its
  separation of paired computation and certificate-size transport agrees with
  this construction; no Coq proof terms were used as Lean evidence.
- **Ending state:** backward NP transport is checked and its status and axiom
  audit are recorded. SAT, exact 3-SAT, and Cook--Levin remain pending.
- **Best next experiment:** begin Milestone 3 with literal syntax and list-based
  clauses and CNF formulas preserving repeated literals and clauses. Define Boolean
  evaluation and prove its equivalence to propositional satisfaction before
  adding finite encodings or making runtime claims.

## 2026-09-09 — CNF syntax and checked Boolean evaluation

- **Starting commit:** `dd5df1a63e0c3970b9bf8b5c012dca9cfe9459b0`;
  clean `main`, with fetched upstream unchanged.
- **Goal:** begin Milestone 3 with occurrence-preserving CNF syntax and prove
  Boolean evaluation equivalent to independent propositional satisfaction.
- **Checked increment:** added generic `CNF.Literal`, `Clause`, `Formula`, and
  Boolean `Assignment`; proved `Literal.eval_eq_true`, `Clause.eval_eq_true`,
  `Formula.eval_eq_true`, and `Formula.satisfiable_iff_exists_eval`. Added
  evaluation equations for empty lists, cons, and append, plus
  `Formula.satisfiable_nil`, `not_satisfiable_of_nil_mem`, and
  `exactWidth_repeated_triple`. Added semantic `SAT`, `ExactKSAT`, and
  `ExactThreeSAT` over natural-number variables; exact k-SAT requires positive
  k and counts repeated literal occurrences.
- **Files:** new `LeanNPHardness/CNF.lean`, root imports,
  `LeanNPHardness/Audit.lean`, README, theorem status, and this journal.
- **Successful checks:** targeted CNF/audit build passed 1,152 jobs; full
  `lake build` passed 1,154 jobs; `git diff --check` passed. The Lean-source
  scan found no `sorry`, `admit`, project-defined `axiom`, or `unsafe`; the
  only `proof_wanted` occurrence remains the explanatory dependency comment.
  The literal correctness audit uses only `propext`; the other six new
  theorem audits use only `propext` and `Quot.sound`. `SAT` and `ExactKSAT`
  depend on no axioms.
- **Failed approaches/blockers:** the first standalone check rejected
  `variable` as a pattern binder because it is reserved Lean syntax; renaming
  it to `v` resolved the parse error. No unresolved proof blocker remains in
  this increment. The initial literal-list design required no normalization,
  machine simulation, or computational assumptions.
- **Useful API discovery:** the pinned Lean `List.any_eq_true` and
  `List.all_eq_true` simplification lemmas directly connect the executable
  list folds to existential/universal satisfaction. Consulted the completed
  Coq `theories/Hardness.v` and installed comparison library's `NP/SAT/SAT.v`
  and `kSAT.v`: lists retain occurrences, empty disjunctions are false, and
  `kSAT` requires positive width. Coq uses finite lists of true variables;
  this increment uses total Boolean assignments and does not yet prove an
  equivalent finite certificate representation. No Coq proof terms were used
  as Lean evidence.
- **Ending state:** the semantic CNF layer builds and its axiom audit is
  recorded. Finite formula/certificate encodings, encoded input-size bounds,
  polynomial-time verifier machines, and Cook--Levin remain pending.
- **Best next experiment:** construct a reusable finite encoding of lists
  from a supplied `FinEncoding`, preserving empty elements and repetitions
  with explicit delimiters. Prove decoder round-trip and encoded length, then
  apply it to signed natural-number literals and nested clause/formula lists.
  Keep the finite-certificate equivalence and TM2 runtime proofs separate.


## 2026-09-09 — extract reusable encodings and machines from the thesis

- User explicitly authorized moving reusable components from `phd-thesis-lean`
  into this repository. Started at clean synchronized `4475e98`; the downstream
  source snapshot was `84be78db5a287f9a40dcb549252063d6db67de73`.
- Added ten independent library modules: `BinaryNatLists`, `RawNatEncoding`,
  `MachineRun`, `FramingMachine`, `SourceOrderMachine`, `BinaryArithmetic`,
  `CountedNatRows`, `CountedRowMachine`, `BooleanListMachine`, and `PairExchange`.
  They import no downstream thesis or p-adic declarations. Existing exact
  encodings, empty-row behavior, output ordering, and time bounds are retained.
- Generalized the former fixed raw-section exchange to arbitrary finite
  component alphabets, including empty alphabets. Finite labels carry popped
  symbols, avoiding any inhabited-alphabet assumption. The new exact interface
  has a `4s+6` upper bound, versus `2s+3` for the old specialized machine.
  Added `MachineAdapters.pairRightComputableInPolyTime` by composing exchange
  with the existing checked left-component adapter.
- Kept comparison/addition tied to their aligned binary-pair encoding. The
  new counted-row names describe their generic meaning; CSP-specific indexed
  occurrence output remains downstream.
- Extraction checks exposed clipped comment boundaries, which were repaired
  before building. Generic exchange's empty-list proofs needed explicit
  intermediate configurations and normalized two-step bounds. All errors
  were resolved with kernel-checked proofs.
- Targeted builds passed for all ten modules. Full `lake build` and twenty
  added headline axiom audits passed; dependencies are only standard
  `propext`, `Classical.choice`, and `Quot.sound`. Prohibited-code scan of
  all 36 Lean files and `git diff --check` passed.
- This increment installs the reusable core. The authorized migration continues
  with bounded-prime components and the downstream dependency/implementation
  replacement; the thesis corollary itself remains Partial.


## 2026-09-09 — extract unary-bounded prime construction

- Continued the explicitly authorized migration after core extraction commit
  `7f90b04`. Added `BoundedPrime`, `IntervalMachines`,
  `UnaryDivisibilityMachine`, and `PrimeSelectionMachine` with no downstream
  imports. The semantic selection contract is now `BoundedPrime.selectPrimeAbove`.
- Preserved the exact unary/padded input encodings and runtime theorems:
  interval generation, divisibility, trial-pair generation, repeated and fused
  divisibility, candidate primality, first-survivor selection, and final
  `selectedPrimeComputableInPolyTime` in `1000(q+1)^6` steps for unary `q`.
  No polynomial-time binary-bound prime search is asserted.
- Exposed only previously private helper declarations that are used across
  the extracted modules; their proofs are unchanged. Moved the shared Boolean
  replication identity into `MachineRun`. The old Boolean fold implementation
  is reused from `BooleanListMachine` rather than copied into prime selection.
- The initial extraction exposed one missing import path for that replication
  identity and a dangling doc comment where the Boolean fold had been removed.
  Both were fixed. Existing simplifier-style warnings in the prime-selector
  proofs remain; no proof is incomplete and no warning represents an axiom.
- Full `lake build` passed (2195 jobs); thirteen new headline audits and the
  twenty core extraction audits use only `propext`, `Classical.choice`, and
  `Quot.sound`. Rechecked all 40 Lean files for prohibited code and all library
  imports for accidental thesis dependencies; both scans passed, as did
  `git diff --check`. The final tree is rebuilt after the semantic documentation
  wording change.
- The upstream library is ready for the downstream pin update. The thesis
  migration removes generic bodies, preserves public theorem names with
  aliases, and uses generic right-component computation for paired scopes.
  SAT verifier/Cook--Levin statuses and the thesis corollary remain unchanged.

## 2026-09-10 — checked binary encoding of CNF languages

- **Starting commit:** `db20c69186d2f717155392ed08772a3c03de1398`;
  clean `main`, with fetched upstream unchanged.
- **Goal:** complete the Milestone 3 finite formula encoding. The intervening
  extraction supplied `BinaryNatLists`, so reuse its checked nested-list
  framing instead of building the generic delimiter encoding proposed by the
  previous daily run.
- **Checked increment:** new `CNFEncoding.lean` packs positive literals as
  `2 * v` and negative literals as `2 * v + 1`, with `Literal.ofNat_toNat` and
  `toNat_injective`. `Formula.ofNatLists_toNatLists` and
  `toNatLists_clause_lengths` retain list shape and occurrence counts.
  `Formula.decode_encode`, `finEncoding`, and `encode_injective` provide
  lossless Boolean serialization; `encode_length` and
  `finEncoding_encode_length` prove the exact `encodedSize`, including all
  formula/clause length frames and packed literal frames. Added `encodedSAT`,
  `encodedExactKSAT`, `encodedExactThreeSAT`, and their acceptance interfaces.
- **Files:** new `LeanNPHardness/CNFEncoding.lean`, root import, audit,
  semantic CNF documentation, README, theorem status, and this journal.
- **Successful checks:** standalone module check passed; targeted module/audit
  build passed 2,194 jobs; full `lake build` passed 2,196 jobs; and
  `git diff --check` passed. The scan of all 41 project Lean files found no
  `sorry`, `admit`, project-defined `axiom`, or `unsafe`; the only
  `proof_wanted` occurrence remains the explanatory dependency comment.
  All fourteen new audits use only `propext`, `Classical.choice`, and
  `Quot.sound` (clause-length preservation and `encode_length` need no choice).
  No new module warnings were emitted; existing extraction warnings remain.
- **Failed approaches/blockers:** no Lean proof route failed. The existing
  encoding decoder and its exact-length theorem discharged the framing work
  without a new parser or normalization pass. No unresolved encoding blocker.
- **Useful API discovery/comparison:** `Encoding.encode_injective` derives
  formula injectivity directly from the finite encoding; nested `List.map_map`
  simplification lifts literal round-trip and length preservation. Consulted
  the completed Coq `SourceAdapter.v` and `Hardness.v`, and the comparison
  library's pinned
  [SAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT.v)
  and
  [kSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/kSAT.v):
  list occurrences and positive exact width agree. Their lambda-term encoding
  and runtime evidence are not evidence for this Lean Boolean/TM2 encoding.
- **Ending state:** CNF-SAT finite formula encoding is checked and audited;
  finite certificates, verifier runtime, exact 3-SAT NP membership, and
  Cook--Levin remain pending.
- **Best next experiment:** prove that evaluation depends only on variables
  occurring in the formula, and construct a finite list of true occurring
  variables agreeing with any supplied total Boolean assignment. Retain
  repetitions if convenient. Bound the certificate by the formula's actual
  encoded bits, rather than by the possibly large maximum variable index;
  keep this semantic/size work separate from the TM2 verifier construction.

## 2026-09-11 — finite SAT certificates with a linear bit bound

- **Starting commit:** `9852d948abae3d35c49b5ebd4021bf1627e7328c`;
  clean `main`, with fetched upstream unchanged and no unpublished commits.
- **Goal:** construct finite certificates from true occurring variables and
  bound their encoded bits by the formula encoding, preserving repetitions.
- **Checked increment:** added `CNFCertificate.lean`: `Literal.var`, clause
  and formula `vars`, and evaluation congruence at all three levels;
  `Certificate.assignment`, `finEncoding`, `verify`, and `verify_sound`;
  `Formula.trueVariables`, `assignment_trueVariables`, and
  `eval_trueVariables`. The payload and occurrence-count bounds yield
  `trueVariables_encode_length_le`, with certificate length at most
  `3 * formula.encodedSize + 1`.
  `satisfiable_iff_exists_bounded_certificate` proves the full bounded
  finite-witness characterization. Added reusable
  `BinaryNatLists.encodeNat_length_eq_size` and `natWireSize_mono` to relate
  binary variable size to its packed literal size.
- **Files:** new certificate module, binary encoding helpers, root import,
  audit, CNF module documentation, README, theorem status, and this journal.
- **Successful checks:** standalone certificate module checking passed;
  binary-size build passed 901 jobs and encoding dependency build passed
  1,145 jobs; full `lake build` passed 2,197 jobs. All fourteen new axiom
  audits use only `propext`, `Classical.choice`, and `Quot.sound` (several
  use smaller subsets, recorded in theorem status). The 42-file Lean scan
  found no prohibited declarations; its sole match is the existing
  explanatory `proof_wanted` comment. `git diff --check` passed. No new
  module warnings; the existing prime-selector simplifier warnings remain.
- **Failed approaches/blockers:** the initial name `variables` is a reserved
  legacy Lean command, like the singular binder rejected on 2026-09-09;
  renamed both occurrence lists to `vars`. The semantic and size proof
  routes then checked without further failures. No unresolved blocker in
  this increment; machine execution and runtime remain separate obligations.
- **Useful API discovery/comparison:** `Num.natSize_to_nat` relates the
  concrete `encodeNat` representation to `Nat.size`; `Nat.size_le_size`
  proves monotonicity. `List.filter_sublist`, `Sublist.map`, and
  `Sublist.sum_le_sum` bound the retained occurrence payload without a
  deduplication pass. Consulted completed Coq `SourceAdapter.v` and
  `Hardness.v`, and installed complexity-library `SharedSAT.v`, `SAT.v`,
  and `SAT_inNP.v` (`varsOfCnf_size`, `assignment_small_size`, `sat_NP`).
  Coq separates compressed finite witnesses from verifier extraction/runtime;
  its assignment compression uses duplicate freedom for an inclusion bound.
  Here filtering the occurrence list gives a sublist bound directly. No Coq
  terms or lambda-calculus runtime results serve as Lean/TM2 evidence.
- **Ending state:** certificate semantics, encoding, and linear bit bound are
  checked and audited; the in-scope increment is ready for commit/push on
  `main`. SAT verifier runtime, exact 3-SAT NP membership, and Cook--Levin
  remain pending. Final commit and remote parity are recorded in run memory.
- **Best next experiment:** isolate natural-variable membership in a framed
  binary certificate list as a finite TM2 machine with an exact output
  theorem and bit-length runtime bound. Reuse the binary comparison and
  framing APIs only after proving any required conversion to their aligned
  input encodings. Then lift literal lookup through clause/formula folds;
  the exact-width check is an additional obligation for exact k-SAT.

## 2026-09-12 — checked at-most-three to exact-three SAT normalization

- **Starting commit:** `2b546d665ad15040e03938ea0cfe034ff2705d03`;
  clean `main`, with fetched upstream unchanged and no unpublished commits.
- **Goal:** take the independent Milestone 3 formula-convention normalization
  item while keeping certificate lookup and verifier runtime pending.
- **Checked increment:** added `CNFNormalization.lean`. `Clause.normalizeThree`
  pads one/two-literal clauses by repeating an existing literal, replaces an
  empty clause with two contradictory triples on zero, and retains longer
  clauses. Clause/formula `eval_normalizeThree` preserve every assignment's
  evaluation; `Formula.satisfiable_normalizeThree` preserves satisfiability.
  `exactWidth_normalizeThree` characterizes exact width three by input width
  at most three, and `atMostThreeToExactThree` packages the semantic reduction.
  Added `encodedAtMostThreeSAT` with the existing binary formula encoding.
  Clause-count and framed-payload bounds yield
  `Formula.normalizeThree_encode_length_le`: at most `26 * encodedSize + 1`
  output bits, including all formula and clause headers. Repeated clauses and
  all literals of nonempty input clauses are retained.
- **Files:** new normalization module, root import, fifteen audits, README,
  roadmap, theorem status, and this journal.
- **Successful checks:** full `lake build` passed 2,198 jobs; all fifteen new
  audits use only standard `propext`, `Classical.choice`, and `Quot.sound`
  (smaller subsets recorded in theorem status). No new module warnings.
  The 43-file source scan found no prohibited declarations and only the
  existing explanatory `proof_wanted` comment. Import scan and
  `git diff --check` passed. Existing prime-selector warnings remain.
- **Failed approaches/blockers:** `rfl` did not remove the final Boolean
  conjunction for a singleton formula; `simp` does. Flattened membership
  quantifiers were in the wrong order for `change`; explicit
  `List.mem_flatMap` witnesses establish both directions. Direct reduction
  of small framed sizes failed, `norm_num` is not imported, and ordinary
  `decide` could not reduce `Nat.size 2` or `Nat.size 3`. Rewriting with
  `encodeNat_length_eq_size`, expressing the numerals as `Nat.bit`, and
  applying `Nat.size_bit`/`size_one` solved the constants with checked proofs.
  No unresolved blocker remains for this increment.
- **Comparison/API discoveries:** consulted Coq `SourceAdapter.v`, `Hardness.v`,
  installed `kSAT.v`, and `FSAT/FSAT_to_SAT.v` (`clause_sat_rep3`,
  `cnf_sat_rep3`, and the duplicated-literal Tseytin clauses). Coq confirms
  that exact width counts repeated entries; its broader Tseytin construction
  and lambda-calculus runtime evidence are not reproduced by this padding
  pass and supply no Lean proof evidence. `List.mem_flatMap` and mapped
  append/sum identities lift the local semantics and size bound directly.
- **Ending state:** normalization semantics and encoded output size are
  checked and audited, ready for commit/push on `main`. TM2 runtime,
  arbitrary-width SAT conversion, exact 3-SAT NP membership, and Cook--Levin
  remain pending. Final commit and remote parity are recorded in run memory.
- **Best next experiment:** return to the verifier path and isolate binary
  equality of two separately supplied natural encodings with a finite TM2
  machine and linear bit-length bound. Use that as the certificate-membership
  kernel; do not silently substitute the aligned `BinaryNatPair` encoding.
  A separate normalization continuation could prove arbitrary-width clause
  splitting with fresh variables before applying this checked padding pass.

## 2026-09-13 — separate-stack binary equality with exact runtime

- **Starting commit:** `127cf2f08b2d83023eb457d705de0fe55ea29935`;
  clean `main`, fetched upstream unchanged, no unpublished commits.
- **Goal:** implement the previous run's proposed binary-equality kernel for
  the Milestone 3 verifier, consuming two separately supplied canonical bit
  strings without assuming conversion to the aligned `BinaryNatPair` format.
- **Checked increment:** added `BinaryEqualityMachine.lean` with finite
  three-stack `BinaryEquality.computer`, one scanning label, and finite
  symbol/aggregate control. `scan_run` proves execution from any accumulator;
  `whole_list` computes word equality, empties both inputs, preserves an
  arbitrary output suffix, and restores initial control in exactly
  `max left.length right.length + 1` TM2 steps. `encodeNat_eq_iff` and
  `natural_run` specialize to natural equality using canonical
  `Computability.encodeNat`. `evalsToInTime` and `natural_evalsToInTime`
  provide bounds of total supplied bit length plus one. Empty words,
  unequal lengths, and differing bits are all covered by the general proof.
- **Files:** new equality module, root import, seven audits, README,
  roadmap, theorem status, and this journal.
- **Successful checks:** standalone module check passed; full `lake build`
  passed 2,199 jobs at 09:11 AEST. All seven new audits and all 222 axiom
  lists in the build log contain only `propext`, `Classical.choice`, and
  `Quot.sound`; `encodeNat_eq_iff` needs only `propext` and `Quot.sound`.
  There are also three axiom-free audit results. The 44-file Lean source/
  config scan found only the existing explanatory `proof_wanted` comment.
  No new module warnings; existing prime-selector warnings remain.
  Import inspection and `git diff --check` passed.
- **Failed approaches/API discoveries:** `stacks` is a reserved token;
  renamed the helper `stackContents`. `Nat.max_add_add_right` is absent;
  `Nat.succ_max_succ` normalizes the simultaneous-cons runtime. Broad `simp`
  unfolded the machine step in the empty/empty base case before matching the
  local theorem; restricted `simpa only` preserves the target. The revised
  proof checked without further failures. `Function.iterate_succ_apply`
  exposes the first step directly, and `decode_encodeNat` gives injectivity
  of canonical binary words without a representation conversion.
- **Coq comparison:** read completed `SourceAdapter.v` and `Hardness.v`,
  plus pinned comparison-library
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v),
  [SAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT.v), and
  [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  `evalVar` uses `list_in_decb Nat.eqb`; extraction separates generic
  equality, list membership, literal evaluation, and clause/formula folds.
  This supports the decomposition only: Coq lambda-calculus bounds are not
  Lean/TM2 evidence and are not transferred to this binary encoding.
- **Ending state:** the equality kernel and exact/linear runtime are checked
  and audited, ready for commit/push on `main`; final hash and remote parity
  are recorded in automation memory. Loading serialized inputs, framed
  certificate traversal, SAT verifier runtime, exact 3-SAT NP membership,
  and Cook--Levin remain pending. No unresolved blocker in this increment.
- **Best next experiment:** construct a query-preserving equality wrapper
  with a scratch stack and proved restoration cost, so the query can be
  compared against successive certificate entries. Then connect framed
  natural extraction and list traversal under a finite dispatcher. Count
  copying/restoration and delimiter parsing explicitly; do not treat the
  preloaded two-stack configuration as a `PairEncoding` input machine.

## 2026-09-14 — binary equality with exact query restoration

- **Starting commit:** `4521457be5529938b585952221da1533fb880177`;
  clean `main`, fetched upstream unchanged, no unpublished commits.
- **Goal:** retain the query across a binary comparison for the Milestone 3
  certificate-membership path, with copying and restoration counted.
- **Checked increment:** added `PreservingBinaryEqualityMachine.lean` with
  four Boolean stacks and finite scan/restore control. `scan_run` saves
  each query bit onto scratch while comparing, proving the arbitrary-suffix
  invariant `query.reverse ++ scratch`; `restore_run` reverses scratch onto
  the query and emits the accumulated result. `whole_list` restores the
  exact original query and initial control, consumes the candidate, empties
  scratch, and retains the output suffix in exactly `max q c + q + 2` TM2
  steps for supplied bit lengths `q` and `c`. `evalsToInTime` bounds this
  by `2q + c + 2`; `natural_run` and `natural_evalsToInTime` specialize to
  canonical binary naturals using the existing `encodeNat_eq_iff` theorem.
  Empty words, unequal lengths, all mismatch positions, and repetitions
  are covered by the general proofs.
- **Files:** new preserving-comparison module, root import, seven headline
  audits, README, roadmap, theorem status, and this journal.
- **Successful checks:** standalone module checking passed on the first
  attempt; full `lake build` passed 2,200 jobs at 09:06 AEST. All seven new
  audits and all 229 reported axiom lists use only `propext`,
  `Classical.choice`, and `Quot.sound`; three further reports are axiom-free.
  The 45-file Lean source/config scan found only the existing explanatory
  `proof_wanted` comment. No new module warnings or downstream imports;
  existing prime-selector simplifier warnings remain. `git diff --check`
  passed, including the staged increment.
- **Failed approaches/blockers:** no Lean proof route failed. Instead of
  copying the query in a separate preliminary pass, the finite comparison
  statement saves each present query bit during the scan. This uses one
  additional scratch stack and counts a separate restoration iteration per
  query bit; both exhaustion transitions are included. No unresolved
  blocker remains in this kernel. It still starts from two preloaded words.
- **Useful API/comparison:** `List.reverse_cons` and `List.append_assoc`
  express the saved-prefix invariant; `Function.iterate_add_apply`
  composes the exact scan and restoration runs. Read the completed Coq
  `SourceAdapter.v` and `Hardness.v`, plus installed comparison-library
  `SharedSAT.v` (`evalVar`, `evalVar_in_iff`) and `SAT_inNP.v`
  (`_term_list_in_decb`, `_term_evalVar`, `sat_NP`). Their decomposition
  reuses a query across list membership tests, motivating query retention.
  Their lambda-calculus extraction bounds are not Lean/TM2 evidence.
- **Ending state:** query-preserving equality and its exact/linear runtime
  are checked and audited, ready for commit/push on `main`. Final commit
  and local/tracking/live-remote parity are recorded in automation memory.
  Serialized loading, framed certificate traversal, SAT verifier runtime,
  exact 3-SAT NP membership, and Cook--Levin remain pending.
- **Best next experiment:** build a finite TM2 extractor for one
  `BinaryNatLists.frame bits ++ suffix`, using its unary length prefix to
  move exactly the payload onto a candidate stack in the original order
  while preserving the suffix and query. Prove the extraction's exact
  runtime before connecting this comparison under a certificate-list
  dispatcher. The outer list length is itself a framed binary natural;
  keep that header/counting obligation explicit.

## 2026-09-15 — ordered single-frame extraction with exact runtime

- **Starting commit:** `ad20a2e92ec5eb85379ac31df255671416f83b3d`;
  clean `main`, fetched upstream unchanged, no unpublished commits. The
  sandboxed fetch could not resolve GitHub; the authorized network escalation
  succeeded and confirmed local/upstream parity before editing.
- **Goal:** extract a single framed candidate in original bit order for the
  Milestone 3 certificate-membership path, preserving the query and unread
  certificate suffix with every parsing/restoration step counted.
- **Checked increment:** added `FrameExtractionMachine.lean`: five Boolean
  stacks, finite prefix/payload/restore labels, and an optional Boolean state.
  `prefix_run` counts the unary prefix; `payload_run` consumes exactly that
  many bits and retains the input suffix; `restore_run` reverses scratch onto
  the candidate. `whole_frame` extracts `BinaryNatLists.frame bits ++ suffix`
  in exactly `3 * bits.length + 3` TM2 steps, including all three phase-ending
  transitions. It preserves the query and candidate suffix, empties both
  work stacks, and resets control. `evalsToInTime` bounds runtime by twice
  the consumed frame length plus one. `natural_run` and
  `natural_evalsToInTime` load canonical `Computability.encodeNat` words for
  the equality kernels. Empty frames and arbitrary suffix bits are covered.
- **Files:** new extraction module, root import, eight audits, README,
  roadmap, theorem status, and this journal.
- **Successful checks:** standalone module check passed after proof repairs;
  full `lake build` passed 2,201 jobs at 09:05 AEST. All eight new audits and
  all 237 reported axiom lists contain only `propext`, `Classical.choice`,
  and `Quot.sound`; three further reports are axiom-free. The 46-file Lean
  source/config scan found only the existing explanatory `proof_wanted`
  comment. No new module warnings; existing prime-selector simplifier
  warnings remain. Import inspection and `git diff --check` passed.
- **Failed approaches/API discoveries:** simplifying both forms of
  `List.replicate_succ` did not commute the accumulated counter tick; the
  existing `MachineRun.replicate_true_append_cons` supplies exactly that
  identity. Two exhaustion-step goals were already discharged by `simp`,
  so subsequent extensionality was removed. Repeating an unrestricted
  `iterate_add_apply` rewrite split the outer `length + 1` instead of the
  intended phase sum; compose one phase at a time with explicit remaining
  costs. `simp only [← definition]` cannot refold a definition; unfold the
  natural frame and size on both sides instead. No unresolved proof blocker.
- **Comparison/design evidence:** inspected `FramingMachine.unframeProgram`
  and its private prefix/payload proofs. That machine consumes the complete
  stream and emits reversed, delimiter-tagged raw fields; this new interface
  stops after one frame and restores payload order. Read completed Coq
  `SourceAdapter.v` and `Hardness.v`, plus installed `SharedSAT.v`
  (`evalVar`, `evalVar_in_iff`) and `SAT_inNP.v` (`_term_list_in_decb`,
  `_term_evalVar`, `sat_NP`). Their equality/membership/evaluator decomposition
  informs the target, but their extracted lambda-term encoding and runtime
  are not Lean/TM2 evidence.
- **Ending state:** single-frame ordered extraction and its exact/linear
  runtime are checked and audited, ready for commit/push on `main`. Final
  commit and local/tracking/live-remote parity are recorded in run memory.
  The contract assumes a complete frame; no malformed-stream parser contract,
  complete certificate traversal, SAT verifier, exact 3-SAT NP membership,
  or Cook--Levin completion is claimed.
- **Best next experiment:** lift extraction and query-preserving equality
  into one finite dispatcher that consumes one framed candidate, emits its
  equality result, and preserves the query and unread certificate suffix.
  Prove the exact sum of both kernel costs and dispatcher transitions. Then
  traverse the certificate using its outer framed binary list count; parsing
  that count and bounding binary decrement remain explicit obligations.


## 2026-09-16 — framed comparison with query restoration

- **Starting commit:** `11479ccca957fe8d460d3fc7b4a5dcf1f2fa5e1c`;
  clean `main`, fetched upstream unchanged, no unpublished commits.
- **Goal:** connect the ordered frame extractor and query-preserving equality
  under one finite TM2 dispatcher for Milestone 3 certificate membership.
- **Checked increment:** added `FrameComparisonMachine.lean` with six Boolean
  stacks, finite phase labels, and paired finite state. Extraction and
  comparison reuse scratch. `extract_stepAux` / `compare_stepAux` and
  `extract_run` / `compare_run` lift the existing kernels with exactly the
  same step counts and preserve the stacks outside each kernel.
  `whole_frame` consumes one complete frame, emits equality, restores the
  preloaded query, preserves unread input/output suffixes, empties
  candidate/scratch/count, and resets control in exactly
  `3c + max(q, c) + q + 5` steps for query/payload bit lengths `q`/`c`.
  `evalsToInTime` bounds this by `2q + 2f + 3` for consumed frame length `f`.
  `natural_run` and `natural_evalsToInTime` specialize to canonical binary
  naturals. Empty frames, unequal lengths, and arbitrary suffixes are covered.
- **Files:** new comparison module, root import, nine audits, README,
  roadmap, theorem status, and this journal.
- **Successful checks:** standalone module check passed after the repair
  below; full `lake build` passed 2,202 jobs. All nine new audits and all 246
  reported axiom lists contain only `propext`, `Classical.choice`, and
  `Quot.sound`; three further reports are axiom-free. The 47-file Lean
  source/config scan found only the existing explanatory `proof_wanted`
  comment. No new module warnings; existing prime-selector simplifier
  warnings remain. Explicit imports and `git diff --check` passed.
- **Failed approaches/API discoveries:** both first-pass statement proofs
  failed only in `push`: after the dependent update rewrite, the appended
  stack tail still contained an embedded lookup. Adding the existing local
  `extractContents_apply` / `compareContents_apply` simplification before
  rewriting the update closes the inductive case. No other proof route
  failed. A reached extraction halt becomes a state reset plus comparison
  `goto` inside the same `TM2.stepAux` call, so no dispatcher step is added.
  Exact finite-run induction excludes stepping past an original halt by
  showing iteration from `none` stays `none`.
- **Comparison/design evidence:** read completed Coq `SourceAdapter.v` and
  `Hardness.v`, and installed `SharedSAT.v` (`evalVar`, `evalVar_in_iff`) /
  `SAT_inNP.v` (`_term_list_in_decb`, `_term_evalVar`, `sat_NP`). Membership
  composes repeated equality and feeds literal/CNF evaluation. Their
  lambda-calculus runtime does not establish this Lean/TM2 binary runtime.
  Rechecked Lean's existing `PairReductionOutputProgram` halt redirection
  and `TM2.stepAux`; the new proof reuses the component theorems directly.
- **Ending state:** framed-candidate comparison is checked and audited,
  ready for commit/push on `main`; final commit and local/tracking/live-remote
  parity are recorded in run memory. The contract assumes a complete frame
  and a preloaded query. Outer list counting, full certificate traversal,
  SAT verifier runtime, exact 3-SAT NP membership, and Cook--Levin remain
  pending; no malformed-input rejection contract is asserted.
- **Best next experiment:** extract the outer framed binary list length onto
  a dedicated remaining-count stack, retaining query and framed payload.
  Lift the existing binary predecessor into that extended layout and prove
  one nonzero-count traversal iteration: one framed comparison followed by
  counted decrement and Boolean membership accumulation. The existing
  `CountedRowMachine` skips a raw count instead of retaining/decrementing it,
  so it does not discharge this obligation.


## 2026-09-17 — retained certificate-list count and zero test

- **Starting commit:** `4409f67508fba7e4bbb52b99a2b88047960d1ea7`;
  clean `main`, fetched upstream unchanged, no unpublished commits.
- **Goal:** load and retain the outer framed binary list count for Milestone 3
  certificate traversal, preserving the preloaded query and unread body.
- **Checked increment:** added `CertificateCountMachine.lean` with seven
  Boolean stacks and finite extraction/check/continuation labels. The
  extractor writes to a dedicated `remaining` stack while retaining the
  private candidate and output stacks. `extract_stepAux` / `extract_run`
  lift exact executions without additional dispatcher steps. `whole_frame`
  loads the header, and `check_step` peeks without consuming the count.
  `checked_frame` / `natural_run` reach the correct zero/nonzero continuation
  in exactly `3b + 4` TM2 steps for binary count length `b`; `list_run`
  specializes to `BinaryNatLists.encodeNatList`, preserving every framed
  element and trailing suffix. `natural_evalsToInTime` bounds the cost by
  `2h + 2` for framed-header length `h`; `list_evalsToInTime` gives `2N + 2`
  for certificate length `N`. Both work stacks empty and control resets.
- **Files:** new module, root import, eleven headline audits, README,
  roadmap, theorem status, and this journal.
- **Successful checks:** standalone Lean check and full `lake build` passed
  (2,203 jobs). All eleven new audits and all 257 reported axiom lists use
  only `propext`, `Classical.choice`, and `Quot.sound`; three further reports
  are axiom-free. The zero characterization uses only `propext` and
  `Quot.sound`. The 48-file Lean source/config scan found only the existing
  explanatory `proof_wanted` comment. No new module warnings; existing
  prime-selector simplifier warnings remain. `git diff --check` passed.
- **Failed approaches/API discoveries:** the first canonical-zero proof
  used broad `simp [decodeNat, decodeNum]`, which unfolded the decoder before
  its round-trip lemma could apply. Explicitly rewriting `decode_encodeNat`
  first closes the forward direction. `encodeNat 0 = []` is not closed by
  `rfl` through the natural-to-Num conversion; `simp [encodeNat, encodeNum]`
  closes the reverse direction. All machine simulation proofs passed their
  first check. `Option.isSome` tests count-stack presence, not the low bit:
  positive even counts must take the nonempty branch. No unresolved blocker
  remains in this initialization kernel.
- **Comparison/design evidence:** read completed Coq `SourceAdapter.v` and
  `Hardness.v`, and the pinned comparison-library
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Their membership/evaluator decomposition uses recursive lists; it does
  not discharge this Lean encoding's framed binary count obligation or its
  TM2 runtime. Reused the existing Lean frame-extraction proof directly.
- **Ending state:** count initialization and non-destructive zero testing
  are checked and audited, ready for commit/push on `main`; final commit and
  local/tracking/live-remote parity are recorded in run memory. The exact
  cost ends at a continuation label before its halt. Canonical complete
  headers are assumed; no malformed-input rejection or header/body
  consistency validation is asserted. Count decrement, certificate traversal,
  the SAT verifier, exact 3-SAT NP membership, and Cook--Levin remain pending.
- **Best next experiment:** lift `FrameComparison` into the seven-stack
  layout while preserving `remaining`, and prove one complete-frame run at
  the same exact cost. Then lift the existing binary predecessor with input
  `remaining`, work `scratch`, and output `candidate`; count the ordered
  transfer back to `remaining` before closing a nonzero-count iteration with
  Boolean membership accumulation. Do not treat the predecessor's separate
  output stack as an in-place decrement.


## 2026-09-18 — framed comparison preserving the certificate count

- **Starting commit:** `c0a50eabdbf1dac242bd9461e6407a7bf7a1285f`;
  clean `main`, fetched upstream unchanged, no unpublished commits.
- **Goal:** lift the framed comparator into the existing seven-stack count
  layout for Milestone 3 certificate traversal, preserving `remaining`.
- **Checked increment:** added `CertificateComparisonMachine.lean`, reusing
  `CertificateCount.Stack` and its Boolean alphabet. `compare_stepAux` and
  `compare_run` lift the existing comparator with the same exact step count
  while preserving arbitrary remaining-count bits. `whole_frame` consumes
  one complete frame, emits equality, restores the query, retains count and
  input/output suffixes, empties candidate/scratch/count, and resets control
  in exactly `3c + max(q, c) + q + 5` steps for query/payload bit lengths
  `q`/`c`. `evalsToInTime` gives bound `2q + 2f + 3` in consumed frame length
  `f`; `natural_run` and `natural_evalsToInTime` cover canonical naturals.
  `list_head_run` compares the first certificate-body entry, preserving all
  later frames, including duplicates, and the original count.
- **Files:** new comparison module, root import, eight audits, README,
  roadmap, theorem status, and this journal.
- **Successful checks:** standalone Lean check passed on its first attempt;
  full `lake build` passed 2,204 jobs at 11:14 AEST. All eight new audits and
  all 265 reported axiom lists use only `propext`, `Classical.choice`, and
  `Quot.sound`; three further reports are axiom-free. The 49-file project
  Lean source/config scan found only the existing explanatory `proof_wanted`
  comment. No new module warnings; existing prime-selector simplifier
  warnings remain. Explicit imports and `git diff --check` passed.
- **Failed approaches/API discoveries:** no proof route failed and no
  unresolved blocker remains in this increment. Reusing the existing stack
  type and alphabet by abbreviation makes the whole-frame configuration
  equality definitional. Redirecting the comparator's reached halt through
  a state reset and `goto` remains inside the same `TM2.stepAux` call, so
  it adds no step. The resulting `done` label is a live continuation; its
  own halt is not counted. Prior push/update simplification repairs were
  reused directly instead of repeating the failed approach.
- **Comparison/design evidence:** read completed Coq `SourceAdapter.v` and
  `Hardness.v`, and pinned upstream
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Their equality-based list membership and CNF verifier provide the semantic
  decomposition, not a Lean proof or a bound for our framed binary TM2 model.
  Rechecked mathlib `TM2.stepAux` and the public Lean predecessor output API.
- **Ending state:** comparison on the count layout is checked and audited,
  ready for commit/push on `main`; final commit and local/tracking/live-remote
  parity are recorded in run memory. This assumes a complete frame and a
  preloaded query. It neither validates nor decrements the retained count.
  Header dispatch, membership accumulation, complete traversal, malformed
  input handling, the SAT verifier, exact 3-SAT NP membership, and Cook--Levin
  remain pending.
- **Best next experiment:** lift `binaryPredComputer` with input `remaining`,
  work `scratch`, and output `candidate`, preserving input/query/count/output.
  The public `binaryPred_outputsInTime` gives the canonical output contract
  and bound `2b + 3` for `b` input bits; internal predecessor configuration
  helpers are private, so use the public computer fields and output witness.
  Prove ordered transfer from `candidate` back to the emptied `remaining`
  through `scratch`, counting both passes. Then compose comparison, decrement,
  and Boolean membership accumulation into one nonzero-count iteration.


## 2026-09-19 — certificate-count predecessor preserving traversal data

- **Starting commit:** `7f83b998c6afb49acb116b96e4639da3bffc5902`;
  clean `main`, fetched upstream unchanged, no unpublished commits.
- **Goal:** embed the existing binary predecessor in the seven-stack
  certificate layout for Milestone 3, with preserved data and a checked cost.
- **Checked increment:** added `CertificatePredecessorMachine.lean`.
  `pred_stepAux` and `pred_run` simulate the predecessor with unchanged exact
  step count and arbitrary input/query/count/output contents preserved.
  `whole_word` consumes `remaining`, empties scratch, and writes the result
  in original bit order onto `candidate`, using the public output witness's
  step count. `evalsToInTime` retains bound `2b + 3` for count bit length `b`.
  `natural_evalsToInTime` gives saturated predecessor including zero and one;
  `list_tail_evalsToInTime` produces the tail length after one element and
  preserves every unread frame, including repetitions. Control resets at
  a live continuation; its own halt is not counted.
- **Files:** new module, root import, seven audits, README, roadmap,
  theorem status, and this journal.
- **Successful checks:** full `lake build` passed 2,205 jobs. All seven new
  audits and all 272 reported axiom lists use only `propext`,
  `Classical.choice`, and `Quot.sound`; three further reports are axiom-free.
  The 50-file project Lean source/config scan found only the existing
  explanatory `proof_wanted` comment. No new module warnings; existing
  prime-selector simplifier warnings remain. `git diff --check` passed.
- **Failed approaches/API discoveries:** defining `State` as the projection
  `binaryPredComputer.σ` prevented typeclass synthesis of `Fintype State`
  during machine construction and caused cascading elaboration failures.
  Abbreviating the public `PredState` directly fixes synthesis. The public
  machine's alphabet and initial-state fields expose everything needed
  without accessing private predecessor helpers. `congr` alone proves the
  lifted `initList`/`haltList` configuration identities; subsequent `funext`
  reported `No goals to be solved` and was removed. The simulation and
  runtime proofs then passed unchanged. No unresolved proof blocker remains.
- **Comparison/design evidence:** read completed Coq `SourceAdapter.v` and
  `Hardness.v`, plus installed comparison-library `SharedSAT.v` (`evalVar`,
  `evalVar_in_iff`) and `SAT_inNP.v` (`_term_list_in_decb`, `_term_evalVar`,
  `sat_NP`). Their recursive-list membership and evaluator decomposition
  provides a comparison baseline; it does not discharge binary count
  management or Lean TM2 runtime. Rechecked mathlib's `TM2.stepAux`,
  `initList`, `haltList`, and `TM2OutputsInTime` definitions.
- **Ending state:** separate-stack count predecessor is checked and audited,
  ready for commit/push on `main`; final commit and local/tracking/live-remote
  parity are recorded in run memory. This is not yet an in-place decrement:
  `remaining` finishes empty and `candidate` holds the result. Header dispatch,
  membership accumulation, full traversal, malformed-input handling, the SAT
  verifier, exact 3-SAT NP membership, and Cook--Levin remain pending.
- **Best next experiment:** prove the ordered transfer
  `candidate -> scratch -> remaining` on the shared seven-stack layout,
  preserving input/query/count/output. Each pop/push/goto can share one
  TM2 step, so target `2p + 2` steps for `p` predecessor-output bits across
  two passes, including exhaustion transitions. Then redirect predecessor
  completion into that transfer, bound `p` by the original count length,
  and compose comparison, in-place decrement, and membership accumulation.


## 2026-09-20 — ordered certificate-count result transfer

- **Starting commit:** `d7a1bc182914ab7b367647d5683722bcae83a890`;
  clean `main`, fetched upstream unchanged, no unpublished commits.
- **Goal:** close the ordered-transfer obligation identified by the prior
  run, moving the predecessor result from candidate back to remaining.
- **Checked increment:** added `CertificateCountTransferMachine.lean` on
  the shared seven-stack layout. `reverse_run` and `restore_run` prove
  exact phase invariants; `whole_word` transfers candidate through scratch
  onto remaining in original order in exactly `2p + 2` TM2 steps for `p`
  candidate bits, including both exhaustion transitions. It preserves
  arbitrary input/query/count/output contents and the remaining-stack
  suffix, empties candidate and scratch, and resets control at a live
  continuation. `evalsToInTime` packages the exact cost. Made the existing
  `binaryPredBits_length_le` public; `predecessor_evalsToInTime` and
  `natural_predecessor_evalsToInTime` use it to bound transfer of an already
  computed predecessor by `2b + 2` in the original count's bit length `b`.
  Empty words and canonical predecessor at zero and one are covered.
- **Files:** new transfer module, the public lemma in `BinaryArithmetic`,
  root import, eight audits, README, roadmap, theorem status, and this log.
- **Successful checks:** targeted module build passed 1,142 jobs; full
  `lake build` passed 2,206 jobs. All eight new audits and all 280 reported
  axiom lists use only `propext`, `Classical.choice`, and `Quot.sound`;
  three further reports are axiom-free. The 51-file project Lean
  source/config scan found only the existing explanatory `proof_wanted`
  comment. No new warnings; existing prime-selector simplifier warnings
  remain. `git diff --check` passed.
- **Failed approaches/API discoveries:** the first check left two stack
  function equalities in the nonempty one-step proofs after `simp`.
  `funext index; cases index <;> rfl` closes those dependent-update goals;
  the exhaustion and iteration proofs needed no repair. Reused the
  existing predecessor-length proof rather than reproving a natural-size
  monotonicity bound. No unresolved proof blocker remains in this kernel.
  Rechecked mathlib `TM2.stepAux`: each pop/branch/push/goto statement is
  one counted step, so both passes cost one step per bit plus exhaustion.
- **Comparison/design evidence:** read completed Coq `SourceAdapter.v`
  and `Hardness.v`, and installed comparison-library `SharedSAT.v`
  (`evalVar`, `evalVar_in_iff`) and `SAT_inNP.v` (`_term_list_in_decb`,
  `_term_evalVar`, `sat_NP`). Their list-membership/evaluator decomposition
  is a design comparison; their lambda encoding and runtime provide no
  Lean evidence for this framed binary count transfer.
- **Ending state:** ordered transfer is checked and audited, ready for
  commit/push on `main`; final commit and local/tracking/live-remote parity
  are recorded in run memory. This kernel starts with a result already on
  candidate. The predecessor and transfer do not yet execute under one
  dispatcher, so complete in-place decrement, membership accumulation,
  header dispatch, full traversal, the SAT verifier, exact 3-SAT NP
  membership, and Cook--Levin remain pending.
- **Best next experiment:** use a finite phase-tagged label/state space to
  redirect predecessor completion into `CertificateCountTransfer.reverse`
  with no additional TM2 step. Lift both checked runs and sum bounds to
  target `4b + 5` for in-place saturated decrement, preserving arbitrary
  input/query/count/output and emptying candidate/scratch. Then connect
  framed comparison, decrement, and Boolean membership accumulation.


## 2026-09-21 — in-place retained certificate-count decrement

- **Starting commit:** `181e96911efa0df69f35506a876aca08910c0e09`;
  clean `main`, fetched upstream unchanged, no unpublished commits.
- **Goal:** connect the checked predecessor and ordered transfer to complete
  in-place saturated decrement on the shared certificate stack layout.
- **Checked increment:** added `CertificateDecrementMachine.lean` with finite
  phase-tagged labels and a product control state. `pred_stepAux` / `pred_run`
  and `transfer_stepAux` / `transfer_run` preserve component step counts;
  `predecessor_run` redirects predecessor halt into transfer in the same
  counted TM2 step. `whole_word` restores `binaryPredBits` to `remaining`
  in exactly the predecessor witness's steps plus `2p + 2` for result bit
  length `p`. `evalsToInTime` bounds the sum by `4b + 5` for original count
  bit length `b`. Input/query/count/output are preserved; candidate/scratch
  finish empty and state resets at a live continuation before its halt.
  `natural_evalsToInTime` handles saturated predecessor, including zero and
  one; `list_tail_evalsToInTime` restores the tail length while preserving
  every unread frame, including repetitions, and all prior comparison output.
- **Files:** new decrement module, root import, ten axiom audits, README,
  roadmap, theorem status, and this log. Reused the existing predecessor
  stack embedding and public execution witness; no sibling repository edits.
- **Successful checks:** standalone Lean check and targeted build passed
  (1,144 jobs); full `lake build` passed 2,207 jobs. All ten new audits and
  all 290 reported axiom lists use only `propext`, `Classical.choice`, and
  `Quot.sound`; three further reports are axiom-free. The 52-file project
  Lean source/config scan found only the existing explanatory `proof_wanted`
  comment. No new warnings; existing prime-selector simplifier warnings
  remain. `git diff --check` passed.
- **Failed approaches/API discoveries:** the first composition proof applied
  `Function.iterate_add_apply` to predecessor-cost plus transfer-cost, putting
  transfer first. Commuting those two summands before rewriting runs the
  predecessor first and closes the proof. Other statement, finite-run,
  natural-count, and runtime proofs checked unchanged. No unresolved proof
  blocker. Rechecked mathlib `TM2.stepAux`: load/goto inside the predecessor
  halt statement adds no counted transition.
- **Comparison/design evidence:** read completed Coq `SourceAdapter.v` and
  `Hardness.v`, plus installed `SharedSAT.v` (`evalVar`, `evalVar_in_iff`)
  and `SAT_inNP.v` (`_term_list_in_decb`, `_term_evalVar`). Their equality,
  list-membership, and evaluator decomposition remains a design comparison;
  no Coq term or lambda-runtime bound is used as Lean evidence.
- **Ending state:** in-place decrement is checked and audited, ready for
  commit/push on `main`; the final commit and local/tracking/live-remote
  parity are recorded in run memory. Comparison/decrement integration,
  membership accumulation, header dispatch, malformed-input handling, full
  traversal, the SAT verifier, exact 3-SAT NP membership, and Cook--Levin
  remain pending.
- **Best next experiment:** connect framed comparison to this decrement
  under one finite dispatcher, retaining the emitted equality bit and all
  later frames. Target summed bound `2q + 2f + 4b + 8` in query/frame/count
  bit lengths, without an extra halt-to-decrement step. Then add Boolean
  membership accumulation and the count-controlled traversal loop.


## 2026-09-22 — one certificate comparison and in-place decrement

- **Starting commit:** `5cbd76f5174eaa3d19d8fa419563e6cd8eaf6e5a`;
  clean `main`, fetched upstream unchanged, no unpublished commits.
- **Goal:** connect framed comparison and in-place count decrement, retaining
  the equality result, query, and every unread certificate frame.
- **Checked increment:** added `CertificateStepMachine.lean` with finite
  phase-tagged labels and a product control state on the shared seven stacks.
  `compare_stepAux` / `compare_run` and `decrement_stepAux` / `decrement_run`
  lift the checked component executions with unchanged costs.
  `comparison_run` redirects the comparison halt directly into decrement;
  `whole_frame` proves exact comparison cost plus predecessor witness steps
  plus `2p + 2` ordered-transfer steps. `evalsToInTime` bounds the total by
  `2q + 2f + 4b + 8` for query/frame/original-count bit lengths. Equality
  is pushed above the unchanged output suffix; query and unread input survive,
  all three work stacks finish empty, and control resets at a live continuation
  before its halt. `natural_evalsToInTime` proves canonical natural equality
  and saturated decrement. `list_head_evalsToInTime` consumes one certificate
  entry, restores the exact tail count, and preserves later frames, including
  repeated entries, and arbitrary trailing input/output.
- **Files:** new step module, root import, ten axiom audits, README, roadmap,
  theorem status, and this log. No sibling repository edits.
- **Successful checks:** standalone Lean check passed on the first attempt;
  targeted module/audit build passed 2,206 jobs; full `lake build` passed
  2,208 jobs. All ten new audits and all 300 reported axiom lists contain
  only `propext`, `Classical.choice`, and `Quot.sound`; three further reports
  are axiom-free. The 53-file project Lean source/config scan found only
  the existing explanatory `proof_wanted` comment. No new warnings; prior
  prime-selector simplifier warnings remain. `git diff --check` passed.
- **Failed approaches/API discoveries:** no proof route failed and no
  unresolved blocker remains for this increment. Reused the prior discovery
  that `Function.iterate_add_apply` executes the right summand first, commuting
  costs before rewriting. Reused `CertificateComparison.compareStack` and
  `compareContents`, lifting the original `FrameComparison` halt directly
  into decrement rather than executing the wrapper's extra continuation.
  Rechecked mathlib `TM2.stepAux`: state reset and goto inside that halt
  replacement share the existing counted step. The decrement lift leaves
  the full shared stack contents untouched by its embedding.
- **Comparison/design evidence:** read completed Coq `SourceAdapter.v` and
  `Hardness.v`, plus installed `SharedSAT.v` (`evalVar`, `evalVar_in_iff`)
  and `SAT_inNP.v` (`_term_list_in_decb`, `_term_evalVar`). Their equality,
  membership, and evaluator decomposition guides the next step; their
  proof terms and lambda-runtime bounds are not Lean evidence.
- **Ending state:** combined comparison/decrement is built and audited,
  ready for commit/push on `main`; final commit and local/tracking/live-remote
  parity are recorded in run memory. Membership accumulation, header dispatch,
  malformed-input handling, full traversal, the SAT verifier, exact 3-SAT
  NP membership, and Cook--Levin remain pending.
- **Best next experiment:** add a constant-cost Boolean accumulation statement
  consuming the emitted equality bit and a prior accumulator from output,
  replacing them with their OR while preserving the output suffix and every
  other stack. Connect it at this step's final continuation, then add the
  retained-count zero test and count-controlled repetition.


## 2026-09-23 — one certificate membership accumulation step

- **Starting commit:** `0e6e8a4be164a531fee0e147df222b786214ad1a`;
  clean `main`, fetched upstream unchanged, ahead/behind 0/0.
- **Goal:** combine the emitted equality bit and a prior membership
  accumulator at the comparison/decrement continuation for Milestone 3.
- **Checked increment:** added `CertificateMembershipStepMachine.lean` on
  the shared seven-stack layout with finite labels and one extra Boolean
  control register. `accumulate_stepAux` and `accumulate_step` consume two
  output bits and push their OR in one TM2 step, preserving the output
  suffix and every other stack. `lift_stepAux` / `lift_run` simulate the
  previous machine with the same cost, replacing its reached halt by
  accumulation. `comparison_decrement_run` preserves the supplied accumulator
  until that continuation; `whole_frame` proves exact connected cost plus
  one. `evalsToInTime` bounds the total by `2q + 2f + 4b + 9` in query,
  consumed-frame, and original-count bit lengths. `natural_evalsToInTime`
  covers canonical natural equality and saturated decrement;
  `list_head_evalsToInTime` preserves all later frames, including repetitions,
  and restores the exact tail count. `accumulated_eq_true_iff` gives the
  separate Boolean semantics. Query and suffixes survive, all work stacks
  empty, and control resets at a live `done` continuation before its halt.
- **Files:** new membership-step module, root import, eleven axiom audits,
  README, roadmap, theorem status, and this journal. No sibling edits.
- **Successful checks:** standalone module check passed after the small
  repair below; full `lake build` passed 2,209 jobs. The semantic audit uses
  only `propext`; the other ten new audits use only `propext`,
  `Classical.choice`, and `Quot.sound`. All 311 reported axiom lists contain
  only those standard axioms; three further reports are axiom-free. The
  54-file Lean source/config scan found only the existing explanatory
  `proof_wanted` comment. No new warnings; existing prime-selector simplifier
  warnings remain. `git diff --check` passed.
- **Failed approaches/API discoveries:** the first `accumulate_stepAux`
  proof left a reflexive dependent-function-update equality after `simp`;
  adding `rfl` closed it. Removed one unused `cfg` simp argument. All other
  proofs passed unchanged. `TM2.stepAux` executes two pops, OR, push, reset,
  and goto inside one counted statement. Mapping the old halted configuration
  to the accumulated output allows a generic exact simulation without
  special-casing the old final label during run induction.
  `Function.iterate_succ_apply'` runs the old whole-frame proof before the
  final accumulation step. No unresolved proof blocker for this increment.
- **Comparison/design evidence:** read the completed sibling Coq
  `SourceAdapter.v` and `Hardness.v`. Local global-opam/library searches did
  not locate the comparison SAT files, so read the pinned upstream
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  (`evalVar`, `evalVar_in_iff`) and
  [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Their list-membership/evaluator decomposition is design guidance only;
  no Coq proof or lambda-runtime bound is Lean evidence. Rechecked the
  pinned local mathlib `TM2.Stmt` and `TM2.stepAux` definitions.
- **Ending state:** membership accumulation is built and audited, prepared
  for commit/push on `main`; final hash and local/tracking/live-remote parity
  are recorded in run memory. Header dispatch, count-controlled repetition,
  malformed-input rejection, literal/formula evaluation, the full verifier,
  exact 3-SAT NP membership, and Cook--Levin remain pending.
- **Best next experiment:** add a retained-count peek before each membership
  step, selecting final output for zero or the next framed entry otherwise.
  Prove exact repeated execution by induction on the certificate list with
  the accumulator invariant; bound each count's binary length by the initial
  count length. Then connect the existing header loader and initial false
  accumulator, retaining explicit dispatcher costs.


## 2026-09-24 — count-controlled certificate membership traversal

- **Starting commit:** `036003593a608da963e974ac7ca3a626ae654cab`;
  clean `main`, fetched upstream unchanged, ahead/behind 0/0.
- **Goal:** connect the checked membership step to retained-count testing
  and complete canonical certificate-body traversal for Milestone 3.
- **Checked increment:** added `CertificateMembershipLoopMachine.lean` with
  finite check/entry/done control over the existing seven stacks.
  `lift_stepAux` / `lift_run` preserve component execution costs;
  `check_step` peeks without consuming count and tests presence rather than
  the low bit. `return_step` costs one step. `entry_run` restores the exact
  tail count and preserves the query and suffixes. `whole_list` proves exact
  repeated execution for every canonical list, including empty lists and
  repetitions, returning membership OR the supplied accumulator. All entries
  are consumed even after a match; count/work stacks finish empty and control
  resets at a live continuation before its halt. `membership_cons` and
  `result_eq_true_iff` state the Boolean semantics separately.
- **Runtime:** `runSteps` records exact costs, including each peek and return
  jump. `count_bits_mono` bounds tail counts by the initial count's bit length.
  `runSteps_le` / `evalsToInTime` give `n * (2q + 4b + 11) + 2F + 1`, where
  n is entry count, q query bits, b initial count bits, and F framed body bits.
  `length_le_body_length` and the existing binary-length bound then yield
  `runSteps_le_bit_bound`: `F * (2q + 4F + 11) + 2F + 1`.
- **Files:** new loop module, root import, fifteen axiom audits, README,
  roadmap, theorem status, and this journal. No sibling edits.
- **Successful checks:** full `lake build` passed 2,210 jobs. All fifteen new
  audits use only `propext`, `Classical.choice`, and `Quot.sound` (the two
  Boolean lemmas omit choice). All 326 reported axiom lists use only those
  standard axioms; three further reports are axiom-free. The 55-file project
  Lean source/config scan found only the existing explanatory `proof_wanted`
  comment. No new warnings; existing prime-selector simplifier warnings
  remain. `git diff --check` passed. Full build output:
  `/tmp/lean-np-hardness-2026-09-24-build.log`.
- **Failed approaches/API discoveries:** extracting an exact cost from
  `CertificateMembershipStep.list_head_evalsToInTime` did not give a
  definitionally suffix-independent step projection, because natural/list
  wrappers transport the runtime witness through equalities. Use the raw
  `whole_frame` theorem with an explicit exact cost, then simplify natural
  equality, predecessor, and list framing. Unfold `entrySteps` during that
  simplification. Broad simp unfolded `FinTM2.step` before `check_step` could
  apply, and rewriting all list lengths prevented a later run rewrite from
  matching. Rewrite the checked step first and isolate the nonempty-count
  fact using `encodeNat_eq_nil_iff.mp`. `decide_or` was unavailable; two
  proposition case splits prove the Boolean membership recurrence directly.
  `Nat.size_le_size` plus `encodeNat_length_eq_size` gives count monotonicity.
  No unresolved blocker remains for this increment.
- **Comparison/design evidence:** read completed sibling Coq `SourceAdapter.v`
  and `Hardness.v`, and pinned upstream
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  (`evalVar`, `evalVar_in_iff`) and
  [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Their membership/evaluator decomposition guides this loop; Coq proof terms
  and lambda-runtime bounds supply no Lean evidence. Rechecked local mathlib
  `TM2.Stmt` / `TM2.stepAux` and the exact-iteration API.
- **Ending state:** complete preloaded-count body traversal is built and
  audited, ready for commit/push on `main`; final hash and local/tracking/live
  remote parity are recorded in run memory. The canonical count, query, and
  accumulator are assumed preloaded. Header dispatch, accumulator
  initialization, malformed-input rejection, literal/formula evaluation,
  exact-width checking, the full verifier, exact 3-SAT NP membership, and
  Cook--Levin remain pending.
- **Best next experiment:** embed the existing header extractor and this loop
  in one finite dispatcher. Direct its completed extraction into the loop's
  count test while pushing the initial false accumulator, preserving query
  and input/output suffixes. Prove exact header-plus-loop execution and a
  polynomial bound in query and full certificate bit lengths, with explicit
  initialization and continuation costs.


## 2026-09-25 — membership from a complete encoded certificate

- **Starting commit:** `d0e4df6002d71c2b7d080573d6b4d533e1d803ff`;
  clean `main`, fetched upstream unchanged, local/tracking/live remote equal.
  Read instructions, roadmap, theorem status, prior journal, and run memory.
- **Goal:** connect framed header extraction and false accumulator
  initialization to the checked membership loop for Milestone 3.
- **Checked increment:** added `CertificateMembershipMachine.lean`, a finite
  seven-stack TM2 dispatcher with header/loop control. It reuses
  `CertificateCount.extractStack` / `extractContents` and the checked
  `FrameExtraction` and `CertificateMembershipLoop` executions.
  `header_stepAux` / `header_run` redirect the extractor's halt to false
  initialization and loop entry in that same counted step;
  `loop_stepAux` / `loop_run` preserve exact loop costs.
  `header_whole_frame` takes exactly `3b + 3` steps for count bit length `b`.
  `whole_list` consumes the complete `BinaryNatLists.encodeNatList`, including
  repetitions, emits membership, preserves query and arbitrary input/output
  suffixes, empties count/work stacks, and resets control. Exact `runSteps`
  is header cost plus loop cost. Separate `runSteps_le_bit_bound` and
  `evalsToInTime` give `N * (2q + 4N + 16) + 4` for query/full-certificate
  bits `q`/`N`; `result_eq_true_iff` gives separate Boolean semantics.
  The final live continuation's halt is excluded.
- **Files:** new module, root import, ten audits, README, roadmap, theorem
  status, and this journal. No sibling repository edits.
- **Successful checks:** standalone Lean check and full `lake build` passed
  (2,211 jobs). Nine new audits use only `propext`, `Classical.choice`, and
  `Quot.sound`; the Boolean semantic lemma uses only `propext` and
  `Quot.sound`. All 336 reported axiom lists contain only those standard
  axioms, with three further axiom-free reports. The 56-file source/config
  scan found only the existing explanatory `proof_wanted` comment.
  No new warnings; existing prime-selector simplifier warnings remain.
  `git diff --check` passed. Full build output:
  `/tmp/lean-np-hardness-2026-09-25-build.log`.
- **Failed approaches/API discoveries:** the first module check passed all
  execution proofs but reported `unknown tactic` at `nlinarith`, which was
  not imported. Replaced it with explicit `Nat.mul_add` and `omega`, using
  `Nat.mul_le_mul` to bound the body product by the full-certificate product;
  no extra import was needed. No unresolved proof blocker. Reusing raw
  extraction avoids the standalone count loader's extra branch and a second
  initialization jump. Mapping halted extractor configurations to output
  with false prepended makes initialization part of generic exact simulation.
- **Comparison/design evidence:** read completed sibling Coq `SourceAdapter.v`
  and `Hardness.v`, plus pinned upstream
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Used the membership-to-variable-evaluation decomposition only as design
  comparison; no Coq term or runtime is Lean evidence. Rechecked local
  mathlib `TM2.stepAux`: push/reset/goto share one counted step.
- **Ending state:** complete encoded-certificate membership kernel built and
  audited, prepared for commit/push on `main`; final hash and
  local/tracking/live-remote parity are recorded in run memory. Query remains
  preloaded and canonical complete inputs are assumed. Serialized query
  loading, malformed-input rejection, literal/formula evaluation, exact-width
  checking, full verifier, exact 3-SAT NP membership, and Cook--Levin remain
  pending.
- **Best next experiment:** load the query from a leading framed natural,
  leaving the encoded certificate on input, then enter this membership
  kernel under finite control. First prove ordered query extraction with
  exact cost and untouched certificate/suffix. Canonical function-level
  packaging will also need a proved encoding interface and query cleanup;
  repeated formula evaluation will need certificate preservation or copying
  because this kernel consumes it.

## 2026-09-27 — membership from a serialized query and certificate

- **Starting commit:** `b089c13c3d2fb59d2dace391df61c8a62fb511bc`;
  clean `main`, fetched upstream unchanged, ahead/behind 0/0. Read AGENTS,
  roadmap, theorem status, prior journal, and automation memory.
- **Goal:** load a leading framed query and connect it to complete certificate
  membership under finite TM2 control for Milestone 3.
- **Checked increment:** added `SerializedMembershipMachine.lean`, reusing
  the seven-stack certificate layout. `queryStack` maps the extractor's
  candidate to query and its untouched query slot to remaining;
  `query_stepAux` / `query_run` retain extraction costs while redirecting
  its halt to membership entry in the same counted step.
  `membership_stepAux` / `membership_run` retain membership costs.
  `query_whole_frame` loads the query in original order in exactly `3q + 3`
  steps, preserving unread input and private stacks. `encodeInput` is a
  framed natural followed by a complete framed natural list. `whole_input`
  consumes this input, including all duplicate entries, retains the query
  and arbitrary input/output suffixes, emits membership, empties count/work
  stacks, and resets control. Zero queries and empty certificates are covered.
  Exact `runSteps` is extraction plus membership; separate
  `runSteps_le_bit_bound` / `evalsToInTime` bound it by `M * (4M + 19) + 7`
  in complete serialized input bits `M`. `result_eq_true_iff` supplies
  separate Boolean semantics. The final continuation halt is excluded.
- **Files:** new module, root import, ten axiom audits, README, roadmap,
  theorem status, and this journal. No sibling repository edits.
- **Successful checks:** standalone Lean check passed on its first attempt;
  full `lake build` passed 2,212 jobs. Nine new audits use only `propext`,
  `Classical.choice`, and `Quot.sound`; the Boolean semantic lemma uses only
  `propext` and `Quot.sound`. All 346 reported axiom lists contain only these
  standard axioms, with three further axiom-free reports. The 57-file Lean
  source/config scan found only the existing explanatory `proof_wanted`
  comment. No new warnings; existing prime-selector simplifier warnings
  remain. `git diff --check` passed. Build output:
  `/tmp/lean-np-hardness-2026-09-27-build.log`.
- **Failed approaches/API discoveries:** no Lean proof route failed and no
  unresolved blocker for this increment. Reused the established exact-run
  lifting pattern, commuting summed costs before `Function.iterate_add_apply`.
  The extractor's untouched query slot can preserve remaining without any
  extra stack or transfer pass. `Nat.mul_le_mul`, `Nat.mul_add`, and `omega`
  suffice to derive the bound in total serialized bits; no tactic import
  was added. Rechecked mathlib `TM2.stepAux` for the reset/goto transition.
- **Comparison/design evidence:** consulted completed sibling Coq
  `SourceAdapter.v` and `Hardness.v`, plus pinned upstream
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Their membership-to-variable-evaluation decomposition remains design
  guidance only; no Coq term or lambda-runtime bound supplies Lean evidence.
- **Ending state:** serialized membership built and audited, prepared for
  commit/push on `main`; final commit and local/tracking/live-remote parity
  are recorded in automation memory. Canonical complete inputs are assumed;
  query cleanup, function-level encoding/witness packaging, malformed-input
  rejection, literal/formula evaluation, exact-width checking, the full SAT
  verifier, exact 3-SAT NP membership, and Cook--Levin remain pending.
- **Best next experiment:** add a query-draining continuation and prove its
  exact linear cleanup cost, then connect the existing terminal membership
  label to canonical `haltList` output. Prove the `Nat × List Nat` encoding
  round trip using `decodeNatPrefix` and `decodeNatListPrefix` before packaging
  the checked machine as a function-level polynomial-time witness. Repeated
  formula evaluation still needs certificate preservation or copying because
  this membership kernel consumes the certificate.

## 2026-09-28 — canonical halting membership output

- **Starting commit:** `8fd9e1cfdb6b1eb0bd8a10966bcfd833d184c831`;
  clean `main`, fetched upstream unchanged, ahead/behind 0/0. Read AGENTS,
  roadmap, theorem status, prior journal, and automation memory.
- **Goal:** clear the retained query and meet mathlib's canonical list-output
  contract, including cleanup and final halting costs, for Milestone 3.
- **Checked increment:** added `CanonicalMembershipMachine.lean` on the same
  seven stacks. `lift_stepAux` / `lift_run` preserve serialized-membership
  costs, redirecting its halt into cleanup. `cleanup_entry_step` counts that
  transition. `cleanup_run` drains any query in exactly `q + 1` steps for
  `q` query bits, preserving all six other stacks, resetting control, and
  halting. `whole_input` combines the membership run, one entry step, and
  cleanup, retaining arbitrary input/output suffixes. `runSteps_le_bit_bound`
  gives `M * (4M + 20) + 9` in full serialized input bits `M`.
  `initList_eq_cfg` / `haltList_eq_cfg` identify canonical configurations;
  `outputsInTime` proves `TM2OutputsInTime` for the membership bit, with every
  non-output stack empty and initial control restored. The final halt is
  included. Zero queries, empty certificates, and repetitions are covered.
- **Files:** new module, root import, ten axiom audits, a cross-reference in
  the serialized-membership module, README, roadmap, theorem status, and this
  journal. No sibling repository edits.
- **Successful checks:** standalone Lean check passed after the local fixes
  below. Full `lake build` passed 2,213 jobs. All ten new audits and all 356
  reported axiom lists contain only `propext`, `Classical.choice`, and
  `Quot.sound`; three further reports are axiom-free. The 58-file Lean
  source/config scan found only the existing explanatory `proof_wanted`
  comment. No new warnings; existing prime-selector simp warnings remain.
  `git diff --check` passed. Final build output:
  `/tmp/lean-np-hardness-2026-09-28-build.log`.
- **Failed approaches/API discoveries:** after simplification, `rfl` could
  not prove the nonempty-query stack update extensionally; `funext index`
  followed by cases on the seven stack indices and `simp` closed it. The
  empty-query step already closed with `simp`, so removed its redundant
  `rfl` and unused simp arguments. All lifting, combined execution, bound,
  and canonical-output proofs passed unchanged. No unresolved blocker.
  A popped bit's presence fits the existing first control register; the
  empty-pop statement resets control and halts in one TM2 step. Rechecked
  mathlib `TM2.stepAux`, `initList`, `haltList`, and `TM2OutputsInTime`.
- **Comparison/design evidence:** read completed sibling Coq `SourceAdapter.v`
  and `Hardness.v`, and pinned upstream
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Their variable-membership and Boolean verifier interfaces guide the
  decomposition only; no Coq proof or lambda-runtime supplies Lean evidence.
- **Ending state:** canonical halting membership built and audited, prepared
  for commit/push on `main`; final commit and local/tracking/live-remote parity
  are recorded in automation memory. Function-level encoding/witness packaging,
  malformed-input rejection, literal/formula evaluation, exact-width checking,
  the full SAT verifier, exact 3-SAT NP membership, and Cook--Levin remain pending.
- **Best next experiment:** define a `Nat × List Nat` finite Boolean encoding
  with the current `encodeInput`; prove its round trip using
  `decodeNatPrefix_encodeNat_append` and `decodeNatListPrefix_encode_append`.
  Package `outputsInTime` as a `TM2ComputableInPolyTime` witness with polynomial
  `X * (4 * X + 20) + 9`. Formula evaluation still needs certificate
  preservation/copying because membership consumes the certificate.

## 2026-09-29 — polynomial-time membership function witness

- **Starting commit:** `453022ecefd1b184d998725ae22155e832d9f642`;
  clean `main`, fetched upstream unchanged, ahead/behind 0/0. Read AGENTS,
  roadmap, theorem status, prior journal, and automation memory.
- **Goal:** finish the framed input encoding and function-level polynomial-time
  packaging of canonical membership for Milestone 3.
- **Checked increment:** added `MembershipComputable.lean`.
  `FramedNatListQuery.encode` serializes `Nat × List Nat` as a framed query
  followed by the complete framed list. `decodePrefix_encode_append` proves
  exact parsing with an arbitrary retained suffix; `decode_encode` supplies
  the round trip for `finEncoding`. `decode_encode_append_nonempty` rejects
  trailing data at the decoder level. `encode_eq_serialized` identifies the
  machine's input, and `encode_length` proves the exact additive bit measure.
  Separate `CanonicalMembership.membership_eq_true_iff` and
  `membership_eq_false_iff` give Boolean semantics. `timePolynomial_eval`
  evaluates `X * (4 * X + 20) + 9`; `computableInPolyTime` packages the existing
  canonical seven-stack TM2 machine with that polynomial and mathlib's
  Boolean output encoding. Cleanup and final halting remain included.
  Zero queries, empty certificates, and repetitions are covered.
- **Files:** new module, root import, ten axiom audits, module cross-references,
  README, roadmap, theorem status, and this journal. No sibling repository edits.
- **Successful checks:** standalone Lean check passed on the first attempt;
  removed one unused `Polynomial.eval_natCast` simp argument. Full `lake build`
  passed 2,214 jobs, including all ten new audits. Eight encoding/semantic
  audits use only `propext` and `Quot.sound`; the polynomial evaluation and
  machine witness additionally use `Classical.choice`. All 366 reported
  axiom lists contain only these standard axioms; three further reports
  are axiom-free. The 59-file Lean source/config scan found only the existing
  explanatory `proof_wanted` comment. No new warnings; existing prime-selector
  simp warnings remain. `git diff --check` passed. Build output:
  `/tmp/lean-np-hardness-2026-09-29-build.log`.
- **Failed approaches/API discoveries:** no proof route failed and no
  unresolved blocker for this increment. The two existing prefix-decoder
  round trips compose with `List.append_assoc`; the empty suffix gives the
  finite encoding. `Equiv.refl Bool` on both alphabets and the polynomial
  evaluation lemma let `simpa` reuse `outputsInTime` without changing the
  machine, bound, or canonical output contract. Decoder suffix rejection
  does not establish machine rejection on malformed streams.
- **Comparison/design evidence:** read completed sibling Coq `SourceAdapter.v`
  and `Hardness.v`, plus pinned upstream
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Their variable-membership/Boolean-verifier decomposition is design guidance
  only. Rechecked local mathlib `TM2ComputableInPolyTime` and its encoding and
  output contracts; no Coq proof term or lambda-runtime supplies Lean evidence.
- **Ending state:** function-level membership is built and audited, prepared
  for commit/push on `main`; the final hash and local/tracking/live-remote
  parity are recorded in automation memory. The witness applies to the exact
  framed Boolean encoding, not automatically to `PairEncoding.finEncoding`.
  Malformed-stream machine rejection, certificate preservation/copying,
  literal/formula evaluation, exact-width checking, the full SAT verifier,
  exact 3-SAT NP membership, and Cook--Levin remain pending.
- **Best next experiment:** add a reusable finite TM2 copying pass for a
  Boolean certificate stream, retaining an ordered backup while providing
  an ordered working copy. Prove exact execution, suffix preservation, and
  a linear bit bound before connecting it to repeated membership queries.
  The current membership machine consumes its certificate, so it cannot yet
  be reused unchanged for every literal of a formula.

## 2026-09-30 — ordered certificate copying with source restoration

- **Starting commit:** `1856a95714ac3cb828737c55907cce78a57ee233`;
  clean `main`, fetched upstream unchanged, ahead/behind 0/0. Read AGENTS,
  roadmap, theorem status, prior journal, and automation memory.
- **Goal:** supply a reusable finite TM2 copying kernel for the certificate
  that repeated literal membership queries will need in Milestone 3.
- **Checked increment:** added `BooleanCopyMachine.lean` with three Boolean
  stacks and finite reverse/restore control. `reverse_run` saves the reversed
  source; `restore_run` pushes each scratch bit onto both source and target.
  `whole_word` restores the source and prepends an ordered working copy to
  an arbitrary target suffix in exactly `2n + 2` steps for source bit length
  `n`, emptying scratch and resetting control. `evalsToInTime` packages that
  linear bound. `certificate_run` and `certificate_evalsToInTime` specialize
  to the entire `BinaryNatLists.encodeNatList` stream, retaining the header,
  order, and repeated entries. Empty words and empty certificates are covered.
  Both exhaustion transitions are counted; the final continuation's halt
  is excluded. Source preservation means this is not canonical `haltList`
  output, and the certificate must already occupy a dedicated source stack.
- **Files:** new module, root import, seven axiom audits, README, roadmap,
  theorem status, and this journal. No sibling repository edits.
- **Successful checks:** standalone Lean check passed on the first attempt.
  Full `lake build` passed 2,215 jobs. All seven new audits and all 373
  reported axiom lists contain only `propext`, `Classical.choice`, and
  `Quot.sound`; three further reports are axiom-free. The 60-file Lean
  source/config scan found only the existing explanatory `proof_wanted`
  comment. No new warnings; existing prime-selector simp warnings remain.
  `git diff --check` passed. Build output:
  `/tmp/lean-np-hardness-2026-09-30-build.log`.
- **Failed approaches/API discoveries:** no proof route failed and no
  unresolved blocker for this kernel. Reused the ordered-transfer induction
  pattern, generalizing both destination suffixes for restoration. Mathlib
  `TM2.stepAux` evaluates both pushes before the loop jump in one counted
  step, so copying adds no extra pass beyond reverse/restore. Extensional
  stack equality after `simp` closes by cases on the three stack indices.
- **Comparison/design evidence:** read completed sibling Coq `SourceAdapter.v`
  and `Hardness.v`, plus pinned upstream
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Their assignment-list membership and variable/literal evaluation decomposition
  guide the repeated-use interface only. The browser fetch failed; direct
  downloads of the same pinned sources succeeded. No Coq proof term or
  lambda-runtime bound supplies Lean evidence.
- **Ending state:** copying is built and audited, prepared for commit/push
  on `main`; final commit and local/tracking/live-remote parity are recorded
  in automation memory. Dedicated-stack loading, copying/membership integration,
  malformed-stream rejection, literal/formula evaluation, exact-width checking,
  the full SAT verifier, exact 3-SAT NP membership, and Cook--Levin remain pending.
- **Best next experiment:** extend the seven-stack certificate layout with
  one backup stack. Lift this copier with source = backup, scratch = scratch,
  and target = input, proving exact execution while preserving query/count/
  output. Then lift `CertificateMembership` while preserving backup and
  connect the two runs, so a query consumes only the working copy and the
  complete certificate remains available for the next literal.

## 2026-10-01 — membership with a retained complete certificate

- **Starting commit:** `0e178bb45a24afd4ea48edd6ab9b1bd3c6f8e8d4`;
  clean `main`, fetched upstream unchanged, ahead/behind 0/0. Read AGENTS,
  roadmap, theorem status, prior journal, and automation memory.
- **Goal:** connect the copier to membership for Milestone 3, retaining the
  complete certificate for subsequent literal queries.
- **Checked increment:** added `PreservingMembershipMachine.lean` with one
  backup stack extending the seven-stack layout and finite phase control.
  `copy_stepAux` / `copy_run` preserve query/count/output data while lifting
  the copier; `membership_stepAux` / `membership_run` lift arbitrary exact
  membership execution while preserving backup. `copy_whole_word` restores
  backup and copies onto input; `membership_entry_step` counts the transition.
  `whole_list` composes both kernels, emitting precisely membership while
  retaining the full framed certificate, query, and input/output suffixes.
  Count/work stacks finish empty and control resets. Exact `runSteps` is
  `2N + 3 + CertificateMembership.runSteps`; `runSteps_le_bit_bound` and
  `evalsToInTime` prove `N * (2q + 4N + 18) + 7` in complete certificate bits
  `N` and raw query bits `q`. Zero queries, empty certificates, and repetitions
  are included. Query and backup are preloaded; the final continuation halt
  is excluded. This is a preserved-data kernel, not canonical list output.
- **Files:** new module, root import, ten axiom audits, README, roadmap,
  theorem status, and this journal. No sibling repository edits.
- **Successful checks:** standalone Lean check passed on the first attempt;
  full `lake build` passed 2,216 jobs. All ten new audits and all 383 reported
  axiom lists contain only `propext`, `Classical.choice`, and `Quot.sound`;
  three further reports are axiom-free. The 61-file Lean source/config scan
  found only the existing explanatory `proof_wanted` comment. No new warnings;
  existing prime-selector simp warnings remain. `git diff --check` passed.
  Build output: `/tmp/lean-np-hardness-2026-10-01-build.log`.
- **Failed approaches/API discoveries:** no proof route failed and no
  unresolved blocker for this increment. Explicit stack-update lemmas let
  statement induction reuse both kernels without reproving their algorithms.
  The copier's `whole_word` ends at a live `done` label, so entering membership
  requires one additional counted step. The lifted halt implements that jump
  and resets control. Rechecked mathlib `TM2.stepAux` and `TM2.step`.
- **Comparison/design evidence:** read completed sibling Coq `SourceAdapter.v`
  and `Hardness.v`, plus pinned upstream
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Their assignment-list membership and Boolean verifier decomposition guide
  the retained-certificate interface only. No Coq proof term or lambda-runtime
  bound supplies Lean evidence.
- **Ending state:** retained-certificate membership is built and audited,
  prepared for commit/push on `main`; final hash and local/tracking/live-remote
  parity are recorded in automation memory. Dedicated-stack loading,
  repeated-query dispatch, malformed-input rejection, literal/formula evaluation,
  exact-width checking, the full SAT verifier, exact 3-SAT NP membership, and
  Cook--Levin remain pending.
- **Best next experiment:** lift framed query extraction into this eight-stack
  layout while preserving backup, then connect it to `PreservingMembership`
  and drain the retained query at the endpoint. Prove exact execution from a
  leading framed query with arbitrary unread formula suffix, leaving backup
  intact and query/work stacks empty for the next literal. Loading the backup
  from the verifier's paired input remains a separate boundary.


## 2026-10-02 — framed lookup with reusable query workspace

- **Starting commit:** `560f0c3974c80c3d91354f528a0a83f80007ec2c`;
  clean `main`, fetched upstream unchanged, ahead/behind 0/0. Read AGENTS,
  roadmap, theorem status, prior journal, and automation memory.
- **Goal:** load and clear one framed query around the retained-certificate
  lookup, leaving the workspace suitable for the next query in Milestone 3.
- **Checked increment:** added `ReusableMembershipMachine.lean`, sharing the
  eight-stack layout with finite query/membership/cleanup/done control.
  `query_stepAux` / `query_run` lift extraction while preserving the backup
  and private stacks; `membership_stepAux` / `membership_run` lift exact
  membership execution and redirect its halt to cleanup. `query_whole_frame`
  loads the query in `3q + 3` steps. `cleanup_entry_step` counts one transition;
  `cleanup_run` drains the query in `q + 1` steps and preserves all seven other
  stacks. `whole_query` emits membership, preserves the complete certificate
  and arbitrary unread input/output suffixes, and clears query/count/work
  stacks at a live `done` label with initial control. Exact `runSteps` is
  extraction plus retained membership plus `q + 2`; `runSteps_le_bit_bound`
  and `evalsToInTime` give `N * (2q + 4N + 18) + 4q + 12`, for raw query bits
  `q` and complete framed certificate bits `N`. `result_eq_true_iff` supplies
  separate Boolean semantics. Zero queries, empty certificates, and repeated
  entries are covered. Backup is preloaded and the final halt is excluded.
- **Files:** new module, root import, twelve axiom audits, previous kernel's
  cross-reference, README, roadmap, theorem status, and this journal.
  No sibling repository edits.
- **Successful checks:** standalone Lean check passed on the first attempt;
  full `lake build` passed 2,217 jobs. All twelve new audits and all 395
  reported axiom lists contain only `propext`, `Classical.choice`, and
  `Quot.sound`; three further reports are axiom-free. The 62-file source/config
  scan found only the existing explanatory `proof_wanted` comment. No new
  warnings; existing prime-selector simp warnings remain. `git diff --check`
  passed. Build output: `/tmp/lean-np-hardness-2026-10-02-build.log`.
- **Failed approaches/API discoveries:** no failed proof route or unresolved
  blocker in this increment. Adapted the existing serialized-query stack lift
  to preserve the eighth stack, and the canonical cleanup induction to end at
  a live continuation. Extraction's terminal transition enters copying in the
  same counted step; membership's live endpoint needs a separate cleanup-entry
  step. Rechecked local mathlib `TM2.stepAux` and `TM2.step`.
- **Comparison/design evidence:** read sibling Coq `SourceAdapter.v` and
  `Hardness.v`, plus pinned upstream
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Assignment-list membership and Boolean formula evaluation guide the reusable
  lookup interface only. No Coq proof terms or lambda-runtime supply Lean evidence.
- **Ending state:** framed lookup and query cleanup are built and audited,
  prepared for commit/push on `main`; final hash and local/tracking/live-remote
  parity are recorded in automation memory. Backup loading, repeated-query
  dispatch, malformed-input rejection, literal/formula evaluation, exact-width
  checking, the full verifier, exact 3-SAT NP membership, and Cook--Levin remain
  pending. This preserved-data kernel is not canonical full-verifier output.
- **Best next experiment:** extend this lookup with a separate outer query-count
  stack and prove a same-cost lift preserving that count. The existing
  `remaining` stack is occupied by each certificate traversal, so it cannot
  also hold the number of unread formula queries. Then connect framed outer
  count loading, lookup, and decrement under a finite repeated-query dispatcher.

## 2026-10-03 — membership preserving an independent outer query count

- **Starting commit:** `24d007a49f1e0d9e6e525d0df03e26a84d44224c`;
  clean `main`, fetched upstream unchanged, ahead/behind 0/0. Read AGENTS,
  roadmap, theorem status, prior journal, and automation memory.
- **Goal:** preserve an outer query count during one reusable lookup for
  Milestone 3, independently of its certificate traversal count.
- **Checked increment:** added `QueryMembershipMachine.lean`, extending the
  eight-stack layout by `outerRemaining` while retaining finite control.
  `lift_stepAux`, `lift_step`, and `lift_run` preserve arbitrary outer words
  through every statement and exact run, including a reached halt, with no
  additional steps. `whole_query` retains the complete framed certificate,
  outer word, and arbitrary input/output suffixes while clearing the lookup
  query/count/work stacks at a live `done` label. `list_head` specializes to
  a canonical query-list body, preserving every unread frame and the original
  list count, including repetitions. Exact `runSteps` and the bound
  `N * (2q + 4N + 18) + 4q + 12` are unchanged for raw query/full-certificate
  bit lengths `q`/`N`, independent of outer-word length. Count decrement,
  loading, and final continuation halt are excluded from this contract.
- **Files:** new module, root import, eight axiom audits, previous kernel's
  cross-reference, README, roadmap, theorem status, and this journal.
  No sibling repository edits.
- **Successful checks:** standalone Lean check passed on the first attempt;
  full `lake build` passed 2,218 jobs. All eight new audits and all 403 reported
  axiom lists contain only `propext`, `Classical.choice`, and `Quot.sound`;
  three further reports are axiom-free. The 63-file Lean source/config scan
  found only the existing explanatory `proof_wanted` comment. No new warnings;
  existing prime-selector simp warnings remain. `git diff --check` passed.
  Build output: `/tmp/lean-np-hardness-2026-10-03-build.log`.
- **Failed approaches/API discoveries:** no failed proof route or unresolved
  blocker in this increment. A tagged `.lookup` stack constructor embeds all
  eight existing stacks without changing the label/state types. The dependent
  update lemma plus statement induction gives same-cost simulation directly;
  `Option.map` states the one-step theorem uniformly at live and halted control.
  Rechecked local mathlib `TM2.stepAux` and `TM2.step`.
- **Comparison/design evidence:** read sibling Coq `SourceAdapter.v` and
  `Hardness.v`, plus pinned upstream
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Assignment-list membership and Boolean verifier composition guide the
  retained-data interface only. No Coq proof terms or lambda-runtime bounds
  supply Lean evidence; Lean retains repeated occurrences.
- **Ending state:** outer-count-preserving lookup is built and audited,
  prepared for commit/push on `main`; final hash and local/tracking/live-remote
  parity are recorded in automation memory. Backup/count loading, outer
  decrement, repeated-query dispatch, malformed-input rejection, literal/formula
  evaluation, exact-width checking, the full verifier, exact 3-SAT NP membership,
  and Cook--Levin remain pending.
- **Best next experiment:** embed `CertificateDecrement` with its `remaining`
  stack mapped to `outerRemaining` and candidate/scratch mapped to the emptied
  lookup workspace. Preserve backup, unread query frames, and emitted result.
  Connect it after the live lookup endpoint and prove that one complete query
  step restores `encodeNat queries.length` from the original nonempty-list
  count. Then add framed outer-header loading and count-controlled iteration.

## 2026-10-04 — reusable lookup with outer query-count decrement

- **Starting commit:** `f90d51271fb4dd3208de4e810673f75f8acde827`;
  clean `main`, fetched upstream unchanged, ahead/behind 0/0. Read AGENTS,
  roadmap, theorem status, prior journal, and automation memory.
- **Goal:** connect the reusable lookup to outer decrement for Milestone 3,
  restoring the unread query count while retaining the certificate and result.
- **Checked increment:** added `QueryMembershipStepMachine.lean`, a finite
  nine-stack dispatcher. `lookup_stepAux` / `lookup_run` retain lookup costs;
  `decrement_stepAux` / `decrement_run` embed the existing decrement with its
  count mapped to `outerRemaining`, preserving arbitrary inner count and
  backup contents. `lookup_whole_query`, `decrement_entry_step`, and
  `decrement_whole_word` isolate both phases and the one-step transition.
  `whole_query` proves exact summed execution with membership on output,
  retained backup and input/output suffixes, and empty query/count/work stacks.
  `list_head` restores `encodeNat queries.length`, preserving repeated query
  and certificate entries. `runSteps_le_bit_bound`, `evalsToInTime`, and
  `list_head_evalsToInTime` give `N * (2q + 4N + 18) + 4q + 4b + 18` for raw
  query/full-certificate/outer-count bit lengths. Backup/count are preloaded;
  positive-count dispatch and the final continuation halt are excluded.
- **Files:** new module, root import, thirteen axiom audits, previous kernel's
  cross-reference, README, roadmap, theorem status, and this journal.
  No sibling repository edits.
- **Successful checks:** standalone Lean check passed after the layout lemma
  below; full `lake build` passed 2,219 jobs. All thirteen new audits and all
  416 reported axiom lists use only `propext`, `Classical.choice`, and
  `Quot.sound`; three further reports are axiom-free. The 64-file Lean
  source/config scan found only the existing explanatory `proof_wanted`
  comment. No new warnings; existing prime-selector simp warnings remain.
  `git diff --check` passed.
  Build output: `/tmp/lean-np-hardness-2026-10-04-build.log`.
- **Failed approaches/API discoveries:** direct `exact decrement_run ...`
  failed with a type mismatch in `decrement_whole_word`: the embedded stack
  function and named nine-stack configuration are pointwise equal but not
  definitionally equal. Added private `decrementCfg_cfg`, unfolding the outer
  configurations and proving stack equality by function extensionality and
  constructor cases; rewriting with it closes the run proof. All other new
  proofs checked unchanged. Used the raw exact decrement theorem rather than
  extracting a suffix-dependent transported witness, as warned in the
  2026-09-24 log. Rechecked mathlib `TM2.stepAux` / `TM2.step`; the live lookup
  endpoint requires one further counted transition. No unresolved blocker.
- **Comparison/design evidence:** read sibling Coq `SourceAdapter.v` and
  `Hardness.v`, plus pinned upstream
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Assignment-list membership and Boolean verifier composition guide the
  retained-data interface only; no Coq term or lambda-runtime supplies Lean
  evidence. Lean retains repeated occurrences.
- **Ending state:** combined lookup/decrement is built and audited, prepared
  for commit/push on `main`; final hash and local/tracking/live-remote
  parity are recorded in automation memory. Backup/count loading, repeated-query
  dispatch, malformed-input rejection, literal/formula evaluation, exact-width
  checking, the full verifier, exact 3-SAT NP membership, and Cook--Levin remain
  pending.
- **Best next experiment:** add a finite outer-count peek and a return
  transition around this step. Prove exact execution over a canonical query-list
  body with a preloaded count, retaining the full backup and pushing membership
  bits in reverse query order onto the output suffix. Bound each tail count and
  query by the original encoded body length. Then lift framed outer-header
  loading while preserving backup and connect it to the loop.

## 2026-10-05 — count-controlled reusable membership queries

- **Starting commit:** `0cdd680ed79c27d696f31409b5e80126c4ee0f4a`;
  clean `main`, fetched upstream unchanged, ahead/behind 0/0. Read AGENTS,
  roadmap, theorem status, prior journal, automation memory, and prior-run
  guidance before choosing the next Milestone 3 increment.
- **Goal:** repeat the checked query lookup/decrement step over a complete
  canonical query-list body with preloaded outer count and certificate.
- **Checked increment:** added `QueryMembershipLoopMachine.lean`, a finite
  nine-stack check/entry/done dispatcher. `lift_stepAux` / `lift_run` preserve
  component costs. `check_step` peeks for count-stack presence without
  consuming it; `return_step` counts the return jump. `entry_run` restores the
  exact tail count. `whole_list` consumes every framed query, including
  repetitions, preserves the complete certificate and arbitrary input/output
  suffixes, and empties all count/workspace stacks at a live continuation.
  `results_cons` and `results_length` separately identify the reverse query
  order and one-bit-per-occurrence output. Empty query/certificate lists and
  natural zero are covered by the general statements.
- **Runtime:** recursive `runSteps` counts one peek and return per query and
  the final zero test. `runSteps_le` bounds traversal inside any larger body
  budget; `runSteps_le_bit_bound` / `evalsToInTime` give
  `Q * (N * (2Q + 4N + 18) + 8Q + 20) + 1` for framed query-body bits `Q` and
  full framed certificate bits `N`. The final continuation halt is excluded.
- **Files:** new module, root import, twelve axiom audits, previous step's
  cross-reference, README, roadmap, theorem status, and this journal.
  No sibling repository edits.
- **Successful checks:** corrected standalone Lean check and full `lake build`
  passed; the latter completed 2,220 jobs. The two output-list lemmas use only
  `propext` and `Quot.sound`; the other ten new audits additionally use
  `Classical.choice`. All 428 reported axiom lists contain only these standard
  axioms, with three further axiom-free reports. The 65-file source/config
  scan found only the existing explanatory `proof_wanted` comment. No new
  warnings; existing prime-selector simp warnings remain. `git diff --check`
  passed. Build output: `/tmp/lean-np-hardness-2026-10-05-build.log`.
- **Failed approaches/API discoveries:** the first `check_step` simplifier
  named nonexistent `QueryMembership.liftContents`; inspection showed the
  layout unfolds through `liftCfg` and `lookupContents`. The first runtime
  `omega` proof treated `encodeNat (query :: queries).length` and
  `encodeNat (queries.length + 1)` as different atoms after simplifying only
  the goal; normalizing `List.length_cons` in the entry/count bounds fixed it.
  Removed one unused simp argument. All other proofs checked unchanged.
  Used the existing explicit `QueryMembershipStep.runSteps` and raw
  `list_head` theorem, avoiding suffix-dependent transported runtime witnesses.
  A fixed body budget and `length_le_body_length` bound both head query bits
  and every remaining count without a maximum-variable-index assumption.
- **Comparison/design evidence:** read sibling Coq `SourceAdapter.v` and
  `Hardness.v`, plus pinned upstream
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Assignment-list membership and verifier decomposition guide the retained
  certificate interface; Coq terms and lambda-runtime bounds supply no Lean
  evidence. Lean retains repeated occurrences. Rechecked local mathlib
  `TM2.stepAux` / `TM2.step` and the existing certificate-loop decomposition.
- **Ending state:** complete preloaded-count query traversal is built and
  audited, prepared for commit/push on `main`; final hash and local/tracking/
  live-remote parity are recorded in automation memory. Header/backup loading,
  malformed-input rejection, literal/formula evaluation, exact-width checking,
  the full verifier, exact 3-SAT NP membership, and Cook--Levin remain pending.
- **Best next experiment:** embed `CertificateCount` header extraction with its
  `remaining` mapped to `outerRemaining` and its workspace mapped to the emptied
  lookup workspace, preserving backup and the independent inner count. Enter
  this loop after extraction and prove exact execution from a complete
  `BinaryNatLists.encodeNatList queries` input plus suffix. Bound header-plus-
  loop cost by full query-list and certificate bit lengths, counting all entry
  transitions. Dedicated certificate loading remains a separate later step.

## 2026-10-06 — membership from a complete encoded query list

- **Starting commit:** `02422be8f0acac7775e4b6f56f0a8c780c6b293b`;
  clean `main`, fetched upstream unchanged, ahead/behind 0/0. Read AGENTS,
  roadmap, theorem status, prior journal, automation memory, and relevant
  prior-run guidance before selecting this Milestone 3 increment.
- **Goal:** load the canonical query-list count from its framed header and
  connect it to the checked repeated-membership loop, retaining the certificate.
- **Checked increment:** added `EncodedQueryMembershipMachine.lean`, a finite
  nine-stack header/loop dispatcher. `header_stepAux` / `header_run` map the
  extractor payload onto `outerRemaining`, preserving arbitrary backup,
  independent inner count, candidate, output, and query data. `loop_stepAux` /
  `loop_run` retain exact component costs. `header_whole_frame` loads a header
  and enters the loop in exactly `3b + 3` steps. `whole_list` consumes the
  complete canonical query encoding, including repeated entries, retains the
  complete certificate and arbitrary input/output suffixes, and emits membership
  bits in reverse query order with all count/workspace stacks empty. Empty
  query/certificate lists and natural zero are covered by the general contract.
- **Runtime:** exact `runSteps` sums extraction and loop execution, including
  loop entry in the extractor's final counted step. `runSteps_le_bit_bound` /
  `evalsToInTime` give `M * (N * (2M + 4N + 18) + 8M + 23) + 4` for full
  framed query-list/certificate bits `M`/`N`. The final live continuation halt
  is excluded; only the certificate remains preloaded.
- **Files:** new module, root import, nine axiom audits, previous loop's
  cross-reference, README, roadmap, theorem status, and this journal.
  No sibling repository edits.
- **Successful checks:** corrected standalone Lean check and full `lake build`
  passed, the latter completing 2,221 jobs. All nine new audits and all 437
  reported axiom lists use only `propext`, `Classical.choice`, and `Quot.sound`;
  three further reports are axiom-free. The 66-file source/config scan found
  only the existing explanatory `proof_wanted` comment. No new warnings;
  existing prime-selector simp warnings remain. `git diff --check` passed.
  Build output: `/tmp/lean-np-hardness-2026-10-06-build.log`.
- **Failed approaches/API discoveries:** direct simplification of the lifted
  `FrameExtraction.whole_frame` had a type mismatch between the explicit
  header stack match and the nested shared layout. Added `headerCfg_cfg`,
  proved by function extensionality and cases on the outer/lookup stack
  constructors, then rewrote both endpoints. All other proofs passed unchanged.
  Reused the underlying `FrameExtraction` kernel directly, as in
  `CertificateMembership`, so its reached halt enters the existing loop test
  without a duplicate count test. Reused the loop's uniform body-budget bound
  with the full query encoding as budget, plus header/count length bounds.
  No unresolved proof blocker in this increment.
- **Comparison/design evidence:** read sibling Coq `SourceAdapter.v` and
  `Hardness.v`, and pinned upstream
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Assignment-list membership and verifier decomposition guide this reusable
  interface only; Coq terms and lambda-runtime bounds supply no Lean evidence.
  Rechecked local mathlib `TM2.stepAux` / `TM2.step`. Repetitions remain intact.
- **Ending state:** full-query-encoding traversal is built and audited, prepared
  for commit/push on `main`; final hash and local/tracking/live-remote parity
  are recorded in automation memory. Certificate loading, malformed-input
  rejection, literal/formula evaluation, exact-width checking, the full verifier,
  exact 3-SAT NP membership, and Cook--Levin remain pending.
- **Best next experiment:** serialize a certificate inside one outer frame,
  followed by the complete query-list encoding. Map the checked extractor's
  payload onto `backup`, preserving the query/count workspace, then enter this
  dispatcher. Prove exact combined execution and a polynomial bound in complete
  serialized bits. This loads the certificate including its own header and
  repeated entries; canonical backup cleanup and halting output follow separately.


## 2026-10-07 — repeated membership from one serialized input

- **Starting commit:** `b450a5afce5eaabfe0297a1612677c1cc8e386b8`;
  clean `main`, fetched upstream unchanged, ahead/behind 0/0. Read AGENTS,
  roadmap, theorem status, prior journal, automation memory, and relevant
  prior-run guidance before selecting this Milestone 3 increment.
- **Goal:** load a leading outer frame containing the complete certificate
  onto backup, then enter complete encoded-query traversal without preloaded
  certificate or counts.
- **Checked increment:** added `SerializedQueryMembershipMachine.lean`, a
  finite nine-stack certificate/membership dispatcher. `certificate_stepAux` /
  `certificate_run` map extracted payload onto backup while preserving arbitrary
  query, remaining count, candidate, output, and outer count. `membership_stepAux`
  / `membership_run` retain exact component costs. `certificate_whole_frame`
  loads any complete frame in exactly `3N + 3` steps, including entry to the
  encoded-query dispatcher in the final extraction step. `encodeInput_length`
  gives exact serialized length `2N + 1 + M` for full certificate/query-list
  bits `N`/`M`. `whole_input` consumes both canonical serialized components,
  retains the loaded certificate and arbitrary input/output suffixes, emits one
  membership bit per query in reverse query order, and empties count/workspace
  stacks. Empty query/certificate lists, natural zero, and repeated occurrences
  are covered by the general contract.
- **Runtime:** exact `runSteps` is certificate extraction plus the existing
  encoded-query cost. `runSteps_le_bit_bound` / `evalsToInTime` give
  `S * (S * (2S + 18) + 8S + 26) + 7` in complete serialized input bits `S`.
  The retained backup and final live continuation halt are outside canonical
  halting-output cleanup; the halt is excluded from this bound.
- **Files:** new module, root import, ten axiom audits, previous dispatcher's
  cross-reference, README, roadmap, theorem status, and this journal.
  No sibling repository edits.
- **Successful checks:** corrected standalone Lean check passed without
  warnings. Full `lake build` passed 2,222 jobs. `encodeInput_length` uses only
  `propext` and `Quot.sound`; the other nine new audits additionally use
  `Classical.choice`. All 447 reported axiom lists use only these standard
  axioms, with three additional axiom-free reports. The 67-file Lean
  source/config scan found only the existing explanatory `proof_wanted`
  comment. No new warnings; existing prime-selector simp warnings remain.
  `git diff --check` passed.
  Build output: `/tmp/lean-np-hardness-2026-10-07-build.log`.
- **Failed approaches/API discoveries:** the first standalone check exposed a
  duplicated `outer` binder in the adapted `certificateCfg_cfg` helper;
  `backup` consequently became implicit and endpoint simplification failed
  with a type mismatch. Corrected the binder to the explicit backup argument;
  the established function-extensionality/stack-cases proof then matched both
  endpoints. No new proof route was needed; all other proofs checked unchanged.
  The exact outer-frame length bounds `2M + 4N` by `2S`, giving a cubic bound
  without assumptions on the maximum natural value or removal of repetitions.
  No unresolved proof blocker in this increment.
- **Comparison/design evidence:** read sibling Coq `SourceAdapter.v` and
  `Hardness.v`, plus pinned upstream
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Assignment-list membership and Boolean verifier decomposition guide the
  retained-data interface only; no Coq terms or lambda-runtime bounds supply
  Lean evidence. Rechecked local mathlib `TM2.stepAux` / `TM2.step` and the
  frame-extractor contract. All input repetitions remain intact.
- **Ending state:** serialized repeated membership is built and audited,
  prepared for commit/push on `main`; final hash and local/tracking/live-remote
  parity are recorded in automation memory. Backup cleanup, canonical halting
  output, function-level encoding/witness packaging, malformed-input rejection,
  literal/formula evaluation, exact-width checking, the full verifier, exact
  3-SAT NP membership, and Cook--Levin remain pending.
- **Best next experiment:** lift this dispatcher into finite cleanup control;
  count the transition from its live membership-done label, drain backup in
  `N + 1` steps, reset initial control, and prove canonical `haltList` output
  with all non-output stacks empty. Then package the serialized pair of natural
  lists and reverse membership results as a polynomial-time function. Keep
  literal signs, clause aggregation, and exact-width checking separate.


## 2026-10-08 — canonical halting output for repeated membership

- **Starting commit:** `62c73ce7079465944cca5456762f14963a6558e6`;
  clean `main`, fetched upstream unchanged, ahead/behind 0/0. Read AGENTS,
  roadmap, theorem status, prior journal, automation memory, and relevant
  prior-run guidance before selecting this Milestone 3 increment.
- **Goal:** drain the retained certificate backup after serialized repeated
  membership and establish canonical halting output with a bit-runtime bound.
- **Checked increment:** added `CanonicalQueryMembershipMachine.lean`, a finite
  nine-stack membership/cleanup dispatcher. `lift_stepAux` / `lift_run` retain
  exact component costs; `cleanup_entry_step` counts the transition from the
  live membership continuation. `cleanup_run` consumes backup in exactly
  `N + 1` steps while preserving arbitrary contents on all eight other stacks,
  restoring initial control, and halting. `whole_input` proves exact execution
  with input/output suffix preservation and one membership bit per query
  occurrence in reverse order. `initList_eq_cfg` / `haltList_eq_cfg` identify
  canonical configurations; `outputsInTime` supplies `TM2OutputsInTime` with
  all non-output stacks empty. Empty lists, zero, and repetitions are covered.
- **Runtime:** exact `runSteps` is serialized traversal plus `N + 2`, for full
  certificate bits `N`. `runSteps_le_bit_bound` and `outputsInTime` give
  `S * (S * (2S + 18) + 8S + 27) + 9` in complete serialized input bits `S`,
  including cleanup entry, backup drain, control reset, and final halt.
- **Files:** new module, root import, ten axiom audits, previous dispatcher's
  cross-reference, README, roadmap, theorem status, and this journal.
  No sibling repository edits.
- **Successful checks:** corrected standalone Lean check passed without
  warnings; full `lake build` passed 2,223 jobs. All ten new audits and all
  457 reported axiom lists use only `propext`, `Classical.choice`, and
  `Quot.sound`; three further reports are axiom-free. The 68-file Lean
  source/config scan found only the existing explanatory `proof_wanted`
  comment. No new warnings; existing `PrimeSelectionMachine` simp warnings
  remain. `git diff --check` passed. Build output:
  `/tmp/lean-np-hardness-2026-10-08-build.log`.
- **Failed approaches/API discoveries:** the first cleanup-step check failed
  at `funext` because simplification had left the backup lookup behind the
  nested `PreservingMembership.membershipContents` definition; the nil case
  similarly retained an unresolved branch. Unfolded that actual layout helper
  instead of the unused `PreservingMembership.cfg`. The second check left
  only the outer-stack equality unresolved; unfolding
  `QueryMembership.lookupContents` in that constructor case closed it. All
  other proofs passed unchanged. Reused the checked single-query canonical
  wrapper pattern, with `backup` as the drained stack and the encoded-query
  initial state as cleanup control. No unresolved proof blocker.
- **Comparison/design evidence:** read sibling Coq `SourceAdapter.v` and
  `Hardness.v`, plus installed Complexity `NP/SAT/SharedSAT.v` and `SAT_inNP.v`.
  Their assignment-list membership and separate verifier decomposition guide
  the interface only; no Coq term or lambda-runtime supplies Lean evidence.
  Lean retains every occurrence without the Coq certificate deduplication.
  Rechecked local mathlib `TM2.stepAux`, `TM2.step`, `initList`, `haltList`,
  and `TM2OutputsInTime`: canonical halting requires initial control and all
  non-output stacks empty, and the cleanup exhaustion step can reset and halt
  in one counted TM2 step.
- **Ending state:** canonical repeated-membership output is built and audited,
  prepared for commit/push on `main`; final hash and local/tracking/live-remote
  parity are recorded in automation memory. Function-level encoding/witness
  packaging, malformed-input rejection, literal/formula evaluation, exact-width
  checking, the full SAT verifier, exact 3-SAT NP membership, and Cook--Levin
  remain pending.
- **Best next experiment:** define a finite Boolean encoding of
  `List Nat × List Nat` matching `SerializedQueryMembership.encodeInput`.
  Parse the outer frame using `readUnary` / `readBits`, decode its complete
  certificate payload, then decode the query list while retaining the suffix.
  Prove the round trip from `readUnary_replicate`, `readBits_append`, and
  `decodeNatListPrefix_encode_append`. Package `outputsInTime` with
  `RawBoolList.finEncoding` and polynomial `X * (X * (2 * X + 18) + 8 * X + 27) + 9`.
  Keep reverse-list membership semantics separate from literal signs, clause
  aggregation, and exact-width checking.


## 2026-10-09 — polynomial-time repeated-membership function witness

- **Starting commit:** `67a9332095a3bd938fa71ac708a63d6cc911ff30`;
  clean `main`, fetch confirmed unchanged upstream, ahead/behind 0/0. Read
  AGENTS, roadmap, theorem status, prior journal, and automation memory.
- **Goal:** finish the serialized list-pair encoding and function-level
  polynomial-time packaging of repeated membership for Milestone 3.
- **Checked increment:** added `QueryMembershipComputable.lean`.
  `FramedNatListQueries` encodes `(queries, certificate)` by framing the full
  certificate before the full query-list encoding. `decodePrefix_encode_append`
  retains any suffix; `decode_encode`, `encode_injective`, and `finEncoding`
  establish lossless finite encoding. `decode_encode_append_nonempty` rejects
  trailing bits at the decoder level; the inner certificate decoder also
  requires complete consumption of its frame. `encode_eq_serialized` matches
  the machine input; `encode_length` gives `2N + 1 + M` in full certificate
  and query-list bits. Separate `CanonicalQueryMembership.membershipResults`
  lemmas identify the loop result, reverse order, and one bit per occurrence.
  `timePolynomial_eval` and `computableInPolyTime` package the same nine-stack
  machine with `RawBoolList.finEncoding` output and polynomial
  `X * (X * (2 * X + 18) + 8 * X + 27) + 9` in complete serialized bits.
  Cleanup and final halt are included; empty lists, zero, and repetitions remain
  covered by the universal statements.
- **Files:** new module, root import, twelve audits, canonical machine module
  cross-reference, README, roadmap, theorem status, and this journal.
  No sibling repository edits.
- **Checks:** corrected standalone Lean check passed without warnings;
  full `lake build` passed 2,224 jobs. All twelve new audits passed: seven
  encoding and three semantic results use only `propext` / `Quot.sound`,
  and the polynomial evaluation and witness additionally use `Classical.choice`.
  All 469 reported axiom lists contain only those standard axioms; three more
  reports are axiom-free. The 69-file source/config scan found only the existing
  explanatory `proof_wanted` comment. No new warnings; existing
  `PrimeSelectionMachine` simp warnings remain. `git diff --check` passed.
  Build log: `/tmp/lean-np-hardness-2026-10-09-build.log`.
- **Failed approach/API discovery:** unrestricted `simp` in the prefix round
  trip rewrote the certificate bit length to `listWireSize` before
  `readBits_append` could match. Disable just `encodeNatList_length` for that
  proof; the existing parser round trips and `FramedNatList.decode_encode`
  then close it. All other proofs passed unchanged. No unresolved proof blocker.
- **Comparison/design evidence:** read sibling Coq `SourceAdapter.v` and
  `Hardness.v`, plus installed Complexity `SharedSAT.v` and `SAT_inNP.v`.
  Their assignment-list membership, separate Boolean verifier correctness,
  and runtime packaging guide the interface only. Coq's certificate compression
  is not imported; Lean retains repetitions. Rechecked local mathlib
  `TM2ComputableInPolyTime`: runtime is evaluated at the declared encoding's
  complete length. No Coq proof term or lambda-runtime supplies Lean evidence.
- **Ending state:** repeated membership is packaged, built, and audited,
  prepared for commit/push on `main`; final commit and local/tracking/live-remote
  parity are recorded in automation memory. This witness uses the serialized
  encoding, not automatically `PairEncoding.finEncoding`. That conversion,
  malformed-stream machine rejection, literal/formula evaluation, exact-width
  checking, the full verifier, exact 3-SAT NP membership, and Cook--Levin remain
  pending.
- **Best next experiment:** retain a Boolean literal polarity through the
  reusable membership kernel, then apply conditional negation to its output
  in one counted step. Prove agreement with `CNF.Literal.eval` under
  `Certificate.assignment` and preserve the existing certificate/query suffix
  invariants. Keep serialized literal extraction, clause aggregation, and
  exact-width checking as separate obligations.


## 2026-10-10 — literal evaluation with a reusable certificate

- **Starting commit:** `5f74efdedbe93db9c6e8ef7af5a0b2251d9c1daf`;
  clean `main`, fetch confirmed unchanged upstream, ahead/behind 0/0. Read
  AGENTS, roadmap, theorem status, prior journal, and automation memory.
- **Goal:** retain literal polarity through reusable membership and connect
  its result to literal evaluation, as the next Milestone 3 increment.
- **Checked increment:** added `LiteralEvaluationMachine.lean`, a finite
  eight-stack TM2 wrapper. `lift_stepAux` / `lift_run` retain the supplied
  negative-polarity bit through exact lookup execution. `sign_stepAux` /
  `sign_step` replace the membership bit by conditional negation in one step,
  changing only output and resetting finite control. `whole_query` preserves
  the complete certificate and arbitrary input/output suffixes and empties
  query/count/workspace. `result_eq_eval` / `result_eq_true_iff` separate Boolean
  semantics; `whole_literal` proves agreement with `CNF.Literal.eval` under
  `Certificate.assignment`. Exact cost is `ReusableMembership.runSteps + 1`;
  `runSteps_le_bit_bound` / `literal_evalsToInTime` give
  `N * (2q + 4N + 18) + 4q + 13` in raw variable/full-certificate bits.
  Universal statements cover both signs, zero, empty certificates, and repeats.
- **Files:** new module, root import, eleven audits, reusable-membership
  cross-reference, README, roadmap, theorem status, and this journal.
  No sibling repository edits.
- **Checks:** corrected standalone Lean check passed without warnings;
  full `lake build` passed 2,225 jobs. The two new semantic audits use only
  `propext` / `Quot.sound`; the nine machine/runtime audits additionally use
  `Classical.choice`. All 480 reported axiom lists contain only those standard
  axioms; three further reports are axiom-free. The 70-file source/config scan
  found only the existing explanatory `proof_wanted` comment. No new warnings;
  existing `PrimeSelectionMachine` simp warnings remain. `git diff --check`
  passed. Build log: `/tmp/lean-np-hardness-2026-10-10-build.log`.
- **Failed approaches/API discoveries:** the first `whole_query` check could
  not rewrite a lifted run through `ReusableMembership.computer.main`; naming
  its actual `.query .prefix` label in the intermediate goal fixes matching.
  The next check rejected an unnecessary `rw [Option.bind_some]` under a
  beta-redex. After rewriting just the run, `exact sign_step ...` closes the
  definitionally equal endpoint. All other proofs passed unchanged. The sign
  register can hold the result after the pop, so no extra state register or
  stack is needed. No unresolved proof blocker remains for this contract.
- **Comparison/design evidence:** read sibling Coq `SourceAdapter.v` and
  `Hardness.v`, plus pinned Complexity
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Their separate variable/literal evaluation and runtime layers guide the
  decomposition only. Local opam/sibling searches did not locate those library
  files, so the pinned upstream sources were read. Rechecked local mathlib
  `TM2.stepAux`: pop, push, load, and goto form one counted step. No Coq proof
  or lambda-runtime supplies Lean evidence; repetitions remain intact.
- **Ending state:** literal evaluation from supplied polarity and a framed
  variable is built and audited, prepared for commit/push on `main`; final
  commit and local/tracking/live-remote parity are recorded in automation
  memory. The complete certificate remains preloaded, and the final live
  continuation halt is excluded. The input is not yet the packed literal
  from `CNF.Formula.finEncoding`. Serialized literal parsing, clause aggregation,
  exact-width checking, the full verifier, exact 3-SAT NP membership, and
  Cook--Levin remain pending.
- **Best next experiment:** prove that the head (default false) of
  `Computability.encodeNat literal.toNat` is the negative-polarity bit and its
  tail is `encodeNat literal.var`, including positive zero's empty encoding.
  Then use ordered frame extraction to load the packed code, split its low
  bit from the raw variable, and connect lookup without unnecessary reframing.


## 2026-10-11 — packed literal frame loading

- **Starting commit:** `a2e19f368f20fd24f12578fd9bd7a0c1d360e7d7`;
  clean `main`, fetch confirmed unchanged upstream, ahead/behind 0/0. Read
  AGENTS, roadmap, theorem status, prior journal, and automation memory.
- **Goal:** load the actual framed even/odd literal code used by the formula
  encoding, isolating the decoding and finite-machine loading obligation.
- **Checked increment:** added `PackedLiteralMachine.lean`.
  `head_encode_toNat` and `tail_encode_toNat` identify the low bit (default
  false) as the negative-polarity flag and the tail as the exact raw variable
  encoding, including positive zero's empty payload. The finite five-stack
  `computer` wraps ordered frame extraction; `lift_stepAux` / `lift_run`
  preserve component costs and redirect its halt to a live split label.
  `split_step` pops the low bit into control in one counted step.
  `whole_frame` / `whole_literal` preserve arbitrary unread input and query
  contents, initially require empty candidate/scratch/count, and leave the
  raw variable on candidate with scratch/count empty. Exact cost is `3b + 4`
  for packed payload bits `b`; `literal_evalsToInTime` gives `2L + 2` in full
  literal frame bits `L`. The final live continuation halt is excluded.
- **Files:** new module, root import, nine audits, literal-evaluation
  cross-reference, README, roadmap, theorem status, and this journal.
  No sibling repository edits.
- **Checks:** corrected standalone module check and full `lake build` passed
  (2,226 jobs). The two new encoding audits use `propext` / `Quot.sound`;
  the seven machine/runtime audits additionally use `Classical.choice`.
  All 489 axiom lists contain only those standard axioms, with three further
  axiom-free reports. The 71-file source/config scan found only the existing
  explanatory `proof_wanted` comment. No new warnings; existing
  `PrimeSelectionMachine` simp warnings remain. `git diff --check` passed.
  Build log: `/tmp/lean-np-hardness-2026-10-11-build.log`.
- **Failed approaches/API discoveries:** initial `simp [Num.cast_bit0]` /
  `simp [Num.cast_bit1]` in the numeral-cast identities left
  `↑2 = 2 ∨ n = 0`. Explicit rewrites with `Num.to_of_nat` and the appropriate
  cast theorem close them without that simplifier normalization. The positive
  zero tail case did not close by `rfl`; `simp [encodeNat, encodeNum]` handles
  the typeclass natural cast. Removed one unused `Function.update` simp
  argument. All remaining machine proofs checked on the first attempt.
  `Computability.encodeNat` uses `Num`, so direct `Num.bit0` / `Num.bit1`
  identities avoid introducing a second representation via `Nat.bits`.
- **Comparison/design evidence:** read sibling Coq `SourceAdapter.v` and
  `Hardness.v`, plus pinned Complexity
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Coq's explicit sign/variable pair and separate assignment membership guide
  the decomposition only; the even/odd bit representation and exact TM2
  runtime are proved in Lean. No Coq proof term, lambda-runtime, or certificate
  deduplication is imported; repetitions remain intact.
- **Ending state:** packed-literal loading is built and audited, prepared for
  commit/push on `main`; the final commit and local/tracking/live-remote parity
  are recorded in automation memory. This loader does not itself evaluate
  literals or supply the complete SAT verifier. Combined evaluation, clause
  aggregation, exact-width checking, canonical full-verifier output, exact
  3-SAT NP membership, and Cook--Levin remain pending.
- **Best next experiment:** inject the loader's candidate into the existing
  eight-stack `query` slot while preserving backup/output/remaining. Retain
  its polarity through `PreservingMembership`, apply conditional negation,
  and drain the raw query. This bypasses framed-query extraction in
  `ReusableMembership`; do not reframe an already extracted variable.


## 2026-10-12 — packed literal evaluation with a reusable certificate

- **Starting commit:** `c443dcdcbcfba7b21259e864931c4e842bbaa76a`;
  clean `main`, fetch confirmed unchanged upstream, ahead/behind 0/0. Read
  AGENTS, roadmap, theorem status, prior journal, automation memory, and
  relevant prior-run guidance.
- **Goal:** connect packed literal loading directly to retained-certificate
  lookup, sign application, and query cleanup for Milestone 3.
- **Checked increment:** added `PackedLiteralEvaluationMachine.lean`, a finite
  eight-stack dispatcher. Factored `ReusableMembership.whole_raw_query` from
  the existing framed proof and added `LiteralEvaluation.whole_raw_query`;
  both expose the already loaded variable without reframing or changing the
  existing machines. `loader_stepAux` / `loader_run` inject candidate into
  query while retaining private data; `loader_whole_literal` preserves arbitrary
  remaining-count/candidate/output/backup contents. `evaluation_entry_step`
  counts the polarity transfer from the loader's live endpoint. Evaluation
  statement/run lifts preserve exact costs. `whole_literal` consumes the actual
  framed even/odd code, agrees with `CNF.Literal.eval` under the certificate
  assignment, preserves backup and input/output suffixes, and clears workspace.
- **Runtime:** exact `runSteps` is `3b + q + PreservingMembership.runSteps + 8`
  in packed payload/raw variable bits `b`/`q`. `runSteps_le_bit_bound` gives
  `N * (2q + 4N + 18) + 3b + q + 15`. `runSteps_le_frame_bound` and
  `literal_evalsToInTime` give `N * (2L + 4N + 18) + 2L + 13` in complete
  literal-frame/certificate bits `L`/`N`. Loader entry, cleanup, and sign
  application are counted; the final live continuation halt is excluded.
  Both signs, zero, empty certificates, and repetitions are covered.
- **Files:** new module, the two raw-entry APIs, loader/evaluator cross-references,
  root import, thirteen audits, README, roadmap, theorem status, and this journal.
  No sibling repository edits.
- **Checks:** raw-entry dependency builds passed; corrected standalone new-module
  check passed without warnings; full `lake build` passed 2,227 jobs. All thirteen
  new audits and all 502 reported axiom lists use only `propext`,
  `Classical.choice`, and `Quot.sound`; three further reports are axiom-free.
  The 72-file Lean source/config scan found only the existing explanatory
  `proof_wanted` comment. No new warnings; existing `PrimeSelectionMachine`
  simp warnings remain. `git diff --check` passed.
  Build log: `/tmp/lean-np-hardness-2026-10-12-build.log`.
- **Failed approaches/API discoveries:** the first standalone new-module check
  rejected extra `funext`/stack cases after `congr 1` had already solved the
  loader configuration equality; removed the redundant tactics. The guessed
  `List.length_tail_le` name is unavailable; rewriting the checked tail identity
  with `List.length_tail` lets `omega` bound variable bits by packed payload
  bits. The actual execution proofs and raw-entry refactor checked on their
  first attempts. Reusing `ReusableMembership.queryContents` makes the loader
  injection definitionally match the eight-stack configuration. No unresolved
  proof blocker remains for this contract.
- **Comparison/design evidence:** read sibling Coq `SourceAdapter.v` and
  `Hardness.v`, plus pinned Complexity
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Their assignment-list membership and separate verifier/runtime layers guide
  the decomposition only. Rechecked local mathlib `TM2.stepAux` / `TM2.step`:
  the polarity load and entry goto share one counted step. No Coq proof term,
  lambda-runtime, or certificate deduplication supplies Lean evidence.
- **Ending state:** packed-literal evaluation is built and audited, prepared
  for commit/push on `main`; final hash and local/tracking/live-remote parity
  are recorded in automation memory. Backup remains preloaded. Clause/formula
  traversal, exact-width checking, tagged-pair input conversion, canonical
  full-verifier output, exact 3-SAT NP membership, and Cook--Levin remain pending.
- **Best next experiment:** at the evaluator's live endpoint, OR the leading
  literal value with a supplied clause accumulator in one counted step using
  the existing two-pop/one-push accumulation pattern. Prove agreement with
  literal disjunction, retain backup and both suffixes, and bound the added
  cost separately. Then add an independent outer literal count for repeated
  clause traversal without conflating it with the inner certificate count.


## 2026-10-13 — one packed-literal clause accumulation step

- **Starting commit:** `1acf1d301fa8afc493d5bd5c2c97f8e428990d1a`;
  clean `main`, fetch confirmed unchanged upstream, ahead/behind 0/0. Read
  AGENTS, roadmap, theorem status, prior journal, automation memory, and
  relevant prior-run guidance.
- **Goal:** combine packed-literal evaluation with one clause-accumulator
  update, as the next Milestone 3 increment.
- **Checked increment:** added `ClauseEvaluationStepMachine.lean`, a finite
  eight-stack wrapper. `accumulate_stepAux` / `accumulate_step` combine the
  two leading output bits using Boolean OR in one step, reset control, and
  preserve every other stack. `lift_stepAux` / `lift_run` retain exact packed
  evaluation costs; `evaluation_run` preserves the supplied accumulator.
  `whole_literal` consumes the canonical literal frame, preserves the complete
  certificate and arbitrary input/output suffixes, and clears workspace.
  Separate `accumulated_eq_true_iff` gives satisfaction semantics;
  `accumulated_eq_clause_append` / `whole_literal_append` identify the updated
  result as the value of the processed clause with this literal appended.
- **Runtime:** exact `runSteps` is `PackedLiteralEvaluation.runSteps + 1`.
  `runSteps_le_frame_bound` / `literal_evalsToInTime` give
  `N * (2L + 4N + 18) + 2L + 14` in full literal-frame/certificate bits `L`/`N`.
  Both signs, zero, empty certificates, arbitrary prior accumulators, and
  repeated entries are covered. The final live continuation halt is excluded.
- **Files:** new module, root import, twelve audits, packed-evaluator
  cross-reference, README, roadmap, theorem status, and this journal.
  No sibling repository edits.
- **Checks:** standalone module check passed on the first attempt without
  warnings; full `lake build` passed 2,228 jobs. The two semantic audits use
  only `propext`; the ten machine/runtime audits additionally use
  `Classical.choice` and `Quot.sound`. All 514 reported axiom lists contain
  only those standard axioms, with three further axiom-free reports. The
  73-file Lean source/config scan found only the existing explanatory
  `proof_wanted` comment. Existing `PrimeSelectionMachine` simp warnings
  remain; no new warnings. `git diff --check` passed.
  Build log: `/tmp/lean-np-hardness-2026-10-13-build.log`.
- **Approach/API discoveries:** no failed proof approaches or unresolved
  blocker for this contract. Reused `CertificateMembershipStep`'s two-pop,
  one-push statement pattern over the eight-stack layout. `liftCfg` folds
  accumulation into a reached old halt, so the evaluator's live endpoint
  followed by one counted step gives the exact cost. `CNF.Clause.eval_append`
  and `Bool.or_comm` align stack-pop order with a forward processed prefix.
- **Comparison/design evidence:** read sibling Coq `SourceAdapter.v` and
  `Hardness.v`, plus pinned Complexity
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  Assignment membership, list occurrence semantics, and the separate Boolean
  verifier/runtime interface guide the decomposition only. Rechecked local
  mathlib `TM2.stepAux` / `TM2.step`: both pops, push, reset, and goto form
  one step. No Coq proof term, lambda-runtime, or certificate deduplication
  supplies Lean evidence.
- **Ending state:** one literal's disjunctive accumulation is built and
  audited, prepared for commit/push on `main`; final hash and local/tracking/
  live-remote parity are recorded in automation memory. Backup and accumulator
  remain preloaded. Repeated clause/formula traversal, exact-width checking,
  tagged-pair input conversion, canonical full-verifier output, exact 3-SAT
  NP membership, and Cook--Levin remain pending.
- **Best next experiment:** follow `QueryMembershipMachine`'s nine-stack
  injection to lift `ClauseEvaluationStep` with a separate `outerRemaining`
  word preserved through exact execution. Specialize to the encoded clause
  head while retaining all unread literal frames and the original clause
  count. Then connect the existing decrement kernel to that outer count;
  do not reuse the inner certificate count for clause traversal.


## 2026-10-14 — packed-literal accumulation with an independent outer count

- **Starting commit:** `6f67a37303cb5e03083c908ce4ee616f43c38c96`;
  clean `main`, fetch confirmed unchanged upstream, ahead/behind 0/0. Read
  AGENTS, roadmap, theorem status, prior journal, and automation memory.
- **Goal:** preserve an independent outer literal count through one packed
  literal's evaluation and clause accumulation, following the previous next
  experiment for Milestone 3.
- **Checked increment:** added `ClauseLiteralMachine.lean`, a finite nine-stack
  embedding of `ClauseEvaluationStep`. `lift_stepAux`, `lift_step`, and
  `lift_run` retain arbitrary `outerRemaining` contents with no extra steps,
  including reached halts. `whole_literal` preserves the full certificate,
  outer word, and arbitrary input/output suffixes while emptying inner
  count/query/workspace. `clause_head` consumes the head packed frame, retains
  all unread literal frames and the original literal count, and preserves
  repeated occurrences. `clause_head_append` gives the updated processed-prefix
  semantics using the independently checked clause-append identity.
- **Runtime:** exact `runSteps` remains `ClauseEvaluationStep.runSteps`;
  `runSteps_le_frame_bound` / `literal_evalsToInTime` give the unchanged
  `N * (2L + 4N + 18) + 2L + 14` in full literal-frame/certificate bits `L`/`N`,
  independent of the retained outer word. The final live continuation halt
  is excluded. Certificate, accumulator, and outer count remain preloaded.
- **Files:** new module, root and audit imports, nine audits, prior-machine
  cross-reference, README, roadmap, theorem status, and this journal.
  No sibling repository edits.
- **Checks:** standalone module check passed on its first attempt without
  warnings. Corrected full `lake build` passed 2,229 jobs. All nine new audits
  and all 523 reported axiom lists use only `propext`, `Classical.choice`, and
  `Quot.sound`; three further reports are axiom-free. The 74-file Lean
  source/config scan found only the existing explanatory `proof_wanted`
  comment. Existing `PrimeSelectionMachine` simp warnings remain; no new
  warnings. `git diff --check` passed.
  Build log: `/tmp/lean-np-hardness-2026-10-14-build.log`.
- **Failed approaches/API discoveries:** no failed proof approaches. The first
  full build reported `Unknown constant` for the nine new audit targets because
  `Audit.lean` imports modules explicitly, independently of the root library;
  adding its missing `ClauseLiteralMachine` import fixed the build. The generic
  nine-stack simulation follows `QueryMembershipMachine`; lifting the entire
  accumulator machine also preserves its state reset and live continuation.
  `List.map_cons`, `List.flatMap_cons`, and `List.append_assoc` align the actual
  formula row encoding with the one-literal contract. No unresolved blocker
  remains for this contract.
- **Comparison/design evidence:** read sibling Coq `SourceAdapter.v` and
  `Hardness.v`, plus pinned Complexity
  [SharedSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SharedSAT.v)
  and [SAT_inNP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/SAT_inNP.v).
  List-occurrence semantics and the separate Boolean verifier/runtime layers
  guide the decomposition only. Rechecked local mathlib `TM2.stepAux` / `step`;
  the stack injection leaves control and counted transitions unchanged.
  No Coq proof term, lambda-runtime, or deduplication supplies Lean evidence.
- **Ending state:** independent literal-count preservation and clause-head
  accumulation are built and audited, prepared for commit/push on `main`;
  final hash and local/tracking/live-remote parity are recorded in automation
  memory. Outer decrement, repeated clause/formula traversal, header loading,
  exact-width checking, tagged-pair conversion, canonical full-verifier output,
  exact 3-SAT NP membership, and Cook--Levin remain pending.
- **Best next experiment:** adapt `QueryMembershipStep`'s decrement injection
  to `ClauseLiteral.Stack`: map the decrement's `remaining` to `outerRemaining`,
  preserving `.evaluation .remaining` and `.evaluation .backup`. Connect the
  live accumulation endpoint to decrement with one counted entry step and
  prove that the clause-head contract ends with the exact tail length. Reuse
  empty candidate/scratch workspace; keep repeated traversal separate.


## 2026-10-15 — check unary splitting extraction and literal movement

- **Starting commit:** `5ab240ea97195f0470db9644e0e00e991ff4bf11`;
  clean `main`, fetch confirmed unchanged upstream, ahead/behind 0/0. Read
  AGENTS, roadmap, theorem status, prior journal, and automation memory.
  Intervening commits completed unary Cook--Levin hardness and added the
  splitting job and an unregistered, nonbuilding `UnarySplitMachine` draft.
  Chose to finish that draft's bounded clause-processing routines rather
  than repeat the older certificate-verifier plan.
- **Checked increment:** repaired and registered `UnarySplitMachine.lean`.
  `extractHandlers_exits`, `extract_exits`, and `moveLit_exits` now build.
  Added `flatMap_dbl_marks`, `flatMap_dbl_encodeLiteral`,
  `signCount_encodeLiteral`, `endClause_not_mem_encodeLiteral`,
  `flatMap_dbl_clause`, and `signCount_clause` to connect the symbol operations
  to even-index renaming and literal occurrence counts. New headline
  `extract_clause_exits` consumes one actual unary-encoded clause, writes
  its doubled literals in reverse order, and adds one count mark per literal,
  preserving arbitrary supplied stack suffixes and base/width registers.
  Empty clauses, zero variables, both signs, and repeated occurrences are
  covered by the universal statements.
- **Runtime/model:** finite mathlib TM2 routines with `Routine.ExitsLE`.
  Clause extraction takes at most `4 * encodedClauseLength + 1` steps,
  including the delimiter; its go flag starts as one mark and ends empty.
  Moving one reversed literal takes at most `4 * (v + 1) + 2` steps for unary
  variable index `v`, with initially/finally empty go flag. These are upper
  bounds, not exact counts or a complete polynomial-time splitting witness.
- **Files:** repaired module, root and audit imports, ten audits, README,
  roadmap, theorem status, and this journal. No sibling repository edits.
- **Checks:** corrected standalone module check passed without warnings;
  full `lake build` passed 2,265 jobs. All ten new audits and all 589 reported
  axiom lists use only `propext`, `Classical.choice`, and `Quot.sound`; three
  further reports are axiom-free. The 110-file source/config scan found only
  the existing explanatory `proof_wanted` comment. Existing linter warnings
  in other modules remain; none in the repaired module. `git diff --check`
  passed. Build log: `/tmp/lean-np-hardness-2026-10-15-build.log`.
- **Failed approaches/API discoveries:** baseline `marks_add` hit maximum
  simplifier recursion because `replicate_add` and `replicate_append_replicate`
  rewrite in opposite directions; `simp only` closes it. Move `sp_ext` below
  the definitions it references, unfold the stack aliases, and expose simp
  failures instead of hiding them under `try`. Unqualified `rw [Nat.add_comm]`
  rewrote the loop index instead of the counter sum; supplying both summands
  fixes the intended invariant. The two final literal branches need explicit
  intermediate stacks for `popOne_exits`; a bare placeholder cannot be inferred
  in the standalone `have`. Replaced deprecated `List.take_succ` with
  `List.take_add_one`. The smaller `TableauStacks` import lacks `GRoutine`;
  its defining module `MachineRoutineUnary` suffices. In the new encoding
  lemma, `simp [← marks]` cannot refold a definition; explicit `change` plus
  `rw [flatMap_dbl_marks]` works. Removed a redundant tactic and unused simp
  arguments. No unresolved proof blocker remains for these contracts.
- **Comparison/design evidence:** read sibling Coq `SourceAdapter.v` and
  `Hardness.v`, and pinned Complexity
  [kSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/kSAT.v).
  Its `kCNF_clause_length` counts list entries and keeps semantic width
  separate from extracted runtime bounds; repeated occurrences must survive.
  This is design guidance only. All symbol, machine, and runtime results
  here are reproduced and kernel-checked in Lean using local mathlib APIs.
- **Ending state:** built and audited increment ready for commit/push on
  `main`; the final commit and local/tracking/live-remote parity are recorded
  in automation memory. Unary Cook--Levin hardness remains checked. Full
  splitting-job emission, formula traversal, interpretation/cleanup, its
  polynomial-time reduction, binary conversion, and SAT/3-SAT NP membership
  remain pending.
- **Best next experiment:** map one doubled literal from `tmpS` into
  `.lit`/`.mark` instructions on `jobRevS` using `moveAll`, preserving an
  arbitrary job suffix. Prove the output is `litJobD l` in the required
  orientation and count the symbol-moving steps. Then use the retained
  literal count to handle short-clause padding and the fresh-variable chain;
  keep emitted-job semantics separate from the interpreter runtime.

## 2026-10-15 — Cook--Levin, NP-completeness, and Max-Cut (interactive session)

- **Starting commit:** `c5b6e76` (after the unary splitting extraction run).
- **Goal:** finish the NP-hardness chain needed by `../phd-thesis-lean` and the
  remaining Milestone 4 results.
- **Checked increments (all on `main`, audited):**
  - `ChainMachine.encodedUnaryExactThreeSAT_NPHard`: a *streaming* SAT to
    exact-3-SAT reduction `CNF.Chain.chainThree` (per literal
    `lᵢ ∨ ¬yᵢ₊₁ ∨ yᵢ` over fresh odd variables), emitted one fixed instruction
    chunk per input symbol and run through the generator's input loop and
    interpreter. **This supersedes the case-split splitting machine:**
    `UnarySplitJob.lean` and `UnarySplitMachine.lean` (including
    `extract_clause_exits` and `moveLit_exits`) were removed. Do not resume the
    `Formula.toExactThree` machine route; the semantic `toExactThree` results
    remain but no machine is needed for them.
  - `BinaryConvert.encodedSAT_NPHard`, `BinaryConvert.encodedExactThreeSAT_NPHard`:
    a unary-to-binary CNF re-encoding machine (unary halving to framed binary).
  - `ExactThreeVerify.encodedExactThreeSAT_NPComplete` and
    `SatVerify.encodedSAT_NPComplete`: verifier machines built on the routine
    framework (`MachineRoutineBound`: `Routine.ExitsLE`, `loop_exitsLE_cons`),
    not on the older component verifier machines.
  - `MaxCutMachine.encodedMaxCut_NPHard` (and the unary version): a Max-Cut
    gadget streamed with the four interpreter registers, composed with the chain
    reduction via `MachineComposition.compositionComputableInPolyTime`.
- **Successful checks:** full `lake build` (2,279 jobs); axiom audit reports only
  `propext`, `Classical.choice`, `Quot.sound`; unfinished-proof scan clean.
- **Lessons:** prove routine runs with `ExitsLE` and induction on the data via
  `loop_exitsLE_cons`; state component lemmas on an arbitrary stack family with
  hypotheses and close state equalities with `funext k; cases k <;> simp`; give
  intermediate states explicitly to induction hypotheses; keep `seq` nesting of a
  routine identical to the order used in its proof.
- **Ending state:** Milestone 4 complete. Milestone 5 library-side hardness for
  exact 3-SAT and Max-Cut is available in both unary and binary encodings; the
  unary versions keep variable/vertex indices polynomial in the input size,
  which suits thesis-side unit-cell models.
- **Best next experiment:** further reductions useful downstream (for example
  NAE-3-SAT or Independent Set) reusing the streaming-job pattern of
  `ChainJob`/`MaxCutJob`; or a dense variable-renaming utility for binary
  instances. Keep thesis-specific mathematics out of this library.
- **Addendum (same session):** `MaxCutVerify.encodedMaxCut_NPComplete` is checked.
  The verifier converts the binary threshold to unary with saturation against a
  unary budget stack (`readLenSat_exits`), avoiding exponential unary values.
  The verifier stack family `VStack` gained `LC`, `CH`, `U2`, `CNT`, `BU`.

## 2026-10-16 — upgrade to Lean and mathlib v4.35.0 (interactive session)

- **Starting commit:** `7b4b9973fb0dd5a1e92806d45b07057bdfc723f8`
- **Goal:** move from Lean `v4.27.0-rc1` to the current stable toolchain so
  that `phd-thesis-lean` can follow.
- **Checked increment:** toolchain and mathlib pinned to `v4.35.0`. Added
  `LeanNPHardness/FinEncoding.lean`, a bundled-alphabet layer over mathlib's
  unbundled `Encoding` and definitional abbreviations for
  `TM2ComputableInPolyTime` and friends. Set
  `backward.isDefEq.respectTransparency := false` package-wide. Repaired proofs
  across the library; see `docs/MATHLIB_MIGRATION.md`.
- **Successful checks:** full `lake build` (2,468 jobs); unfinished-proof scan
  clean; axiom audit reports only `propext`, `Classical.choice`, `Quot.sound`.
- **Lessons:** most breakage is transparency. `simpa … using! h` restores the
  default-transparency close; unfold a routine before `convert`; replace
  `congr 1` on machine configurations with `apply congrArg`; add `flip` to
  iterate simp sets. A build-log-driven script applied the first two fixes.
- **Ending state:** library builds on `v4.35.0`. `phd-thesis-lean` must move
  with it (its own `leanOptions` and the encoding renames).


## 2026-10-16 — dense CNF renaming and quadratic unary output size

- **Starting commit:** `21e6eb462b14c0b612895b4ff03add15eea54e70` on clean
  `main`. Fetch confirmed local/tracking parity, ahead/behind 0/0. Read the
  instructions, roadmap, status, prior journal, and automation memory. The
  intervening interactive work completes Cook--Levin, SAT/3-SAT and Max-Cut
  NP-completeness and upgrades Lean/mathlib to v4.35.0; the old splitting
  machine and component-verifier assembly plans are superseded.
- **Goal:** the latest journal's suggested dense-variable utility for binary
  instances, supporting Milestone 5 constructions whose size depends on
  variable indices.
- **Checked increment:** `CNFRenaming.lean` defines generic polarity-preserving
  `Literal.rename` / `Formula.rename`, an auxiliary `variableDictionary`,
  `denseIndex`, `denseRename`, and executable assignment transport.
  `eval_denseRename_denseAssignment` and `satisfiable_denseRename` prove both
  directions of satisfaction preservation. `rename_clause_lengths`,
  `exactWidth_denseRename`, and `exactKSAT_denseRename` retain all widths and
  the positive-k guard. `mem_vars_denseRename` proves that the output support
  is exactly `[0, dictionary.length)`; `denseIndex_inj` forbids identifying
  distinct occurring variables. Only the auxiliary dictionary is deduplicated
  (mathlib keeps rightmost occurrences); the formula's repetitions, order,
  polarities, and empty clauses survive.
- **Size/model boundary:** `denseRename_var_lt_encodedSize` bounds every output
  variable by original binary bit length `n`. The independent generic lemma
  `Unary.encode_length_le_of_vars_lt` bounds output by occurrences times the
  variable bound plus clause count. `denseRename_unary_length_le` derives
  at most `n * (n + 1)` unary symbols. These are executable semantic and size
  results, not a finite TM2 implementation or a polynomial-time reduction.
- **Files:** new module, root/audit imports, twelve audits, README, roadmap,
  theorem status, and this log. Added current-status context so historical
  pending-verifier notes do not override the newer completed results.
- **Checks:** targeted module build passes 1,298 jobs; full `lake build` passes
  2,469 jobs. All twelve new audits pass: three use `propext`/`Quot.sound`,
  nine additionally use `Classical.choice`. All 642 audit lists contain only
  those standard axioms; three further reports are axiom-free. The 129-file
  Lean source/config scan finds only the existing explanatory `proof_wanted`
  comment. No warnings in the new module; existing migration/deprecation
  warnings elsewhere remain. `git diff --check` passes. Build log:
  `/tmp/lean-np-hardness-2026-10-16-build.log`.
- **Failed approaches/API discoveries:** the generic evaluation simplification
  leaves a definitionally equal `Clause.eval` application, closed with `rfl`.
  `omega` does not distribute products of variables; normalize with
  `Nat.add_mul`/`Nat.mul_add` before arithmetic. Supply explicit `List.mem_map`
  witnesses instead of expecting `simp` to construct them. Induction exposes
  `List (Clause Nat)`, so use `Formula.vars F` outside its namespace.
  A direct Dedup import warned about the new module system; trying `module`
  failed because it cannot import legacy `CNFCertificate`. Removed the
  redundant import and retained repository conventions: the two existing
  imports already expose the needed list API. Useful facts are
  `List.getElem?_idxOf`, `List.idxOf_inj`, `List.Nodup.idxOf_getElem`, and
  `List.dedup_sublist.length_le`. No remaining proof blocker for this scope.
- **Comparison evidence:** consulted sibling Coq `SourceAdapter.v` (bounds from
  the maximum variable and retention of repeated literals), `Hardness.v`
  (semantic/runtime separation), and pinned Complexity
  [kSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/kSAT.v)
  (`kCNF_clause_length` counts list entries). All new definitions and proofs
  are reproduced and kernel-checked in Lean; no sibling files were edited.
- **Ending state:** verified increment prepared for commit and push on `main`;
  commit hash and final local/tracking/live-remote parity are recorded in
  automation memory.
- **Best next experiment:** implement a finite-machine lookup over an ordered
  framed dictionary, returning `idxOf` (or dictionary length when absent)
  with a unary position counter while preserving dictionary/query data. Reuse
  the binary comparison kernel and routine framework, then assemble dictionary
  construction and occurrence-preserving formula traversal. Keep its runtime
  separate from the already checked output-size theorem.

## 2026-10-17 — polynomial-time first matching dictionary position

- **Starting commit:** `81cd3f8d877c1ff6417048da31f35fa684404888` on clean
  `main`. Fetch confirmed local/tracking parity, ahead/behind 0/0. Read
  instructions, roadmap, status, prior journal, and automation memory.
- **Goal and route:** advance Milestone 5's dense-variable lookup. Inspection
  showed `CanonicalQueryMembership` already computes every dictionary-entry
  membership bit in reverse order. Reuse it with a singleton query and add
  a first-match postprocessor, avoiding another framed-list parser. This
  completes canonical lookup; preservation across repeated lookups is separate.
- **Checked increment:** new `FirstMatchMachine.lean` defines a finite
  three-stack routine, moving the reversed comparison stream into original
  dictionary order, then counting false bits until the first true. The rest
  of the stream is consumed without changing the count. `scan_run` and
  `scan_exits` take exactly `m + 1` steps, preserving arbitrary unrelated
  input and output suffixes. `routine_exits` and `outputsInTime` include
  reversal, empty non-output stacks, state reset, and halting in `3m + 2`
  steps. `computableInPolyTime` packages this linear postprocessor.
  `firstMemberComputableInPolyTime` uses checked generic TM2 composition
  with the existing membership machine. `firstMember_le_length`,
  `firstMember_singleton`, `firstMember_singleton_eq_length`, and
  `firstMember_denseIndex` give the size bound, first-occurrence `idxOf`
  semantics, exact absence sentinel, and dense-renaming interface. Empty
  dictionaries and repeated entries are included without normalization.
- **Model and boundary:** full lookup input is `(dictionary, membershipList)`
  under `FramedNatListQueries.finEncoding`, measured by its complete serialized
  Boolean length; output uses `unaryFinEncodingNat`. The full polynomial is
  supplied by `compositionComputableInPolyTime`, including transfer costs;
  `3m + 2` is the postprocessor cost alone. Dense dictionary construction,
  retention across lookups, and CNF occurrence traversal remain pending.
- **Files:** new module, root/audit imports, twelve audits, README, roadmap,
  theorem status, and this log.
- **Checks:** targeted build passes 1,326 jobs; full `lake build` passes
  2,470 jobs. All twelve new audit lists use only `propext`, `Classical.choice`,
  and `Quot.sound`; all 654 reported lists are standard, with three additional
  axiom-free reports. The 130-file Lean source/config scan finds only the
  pre-existing explanatory `proof_wanted` comment. No new-module warnings;
  existing migration/deprecation warnings elsewhere remain. `git diff --check`
  passes. Full build log: `/tmp/lean-np-hardness-2026-10-17-build.log`.
- **Failed approaches/API discoveries:** a bare `lake env lean` check does
  not apply the package's Lean 4.35 transparency option and failed at derived
  `Fintype`; use `lake build <module>`. Even with package options, rewriting
  through routine/encoding aliases sometimes needs `change` to expose the
  concrete configuration or function. Prove the combined arithmetic cost
  separately with `omega`, rather than expecting `simp` to collect multiples.
  `compositionComputableInPolyTime` takes three encodings and both functions
  explicitly before its two witnesses. `List.replicate_succ'` aligns suffix
  accumulation; `List.idxOf_le_length` and `List.idxOf_eq_length_iff` give the
  semantic boundary lemmas. No remaining blocker for this scope.
- **Comparison evidence:** reread sibling Coq `SourceAdapter.v` (maximum-variable
  bounds) and `Hardness.v` (separate runtime witness and correctness), and pinned
  Complexity [kSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/kSAT.v)
  (list-entry widths and separate time extraction/bounds). All new proofs are
  checked in Lean; no Coq terms or sibling edits are part of this increment.
- **Ending state:** verified increment prepared for commit/push on `main`;
  commit hash and final local/tracking/live-remote parity are recorded in
  automation memory.
- **Best next experiment:** give direct `(query, dictionary)` lookup its own
  finite encoding by serializing `(dictionary, [query])`; require the decoder
  to recognize a singleton membership list, prove its round trip, and reuse
  this same machine to package `List.idxOf`. Then retain the dictionary via
  the pair-left adapter before assembling repeated occurrence renaming.


## 2026-10-18 — direct polynomial-time natural/dictionary lookup

- **Starting commit:** `0571ef7f0bb3fe422efe9371e7bc54ac248d3119` on clean
  `main`. Fetch confirmed local/tracking parity, ahead/behind 0/0. Read
  instructions, roadmap, theorem status, prior journal and automation memory.
- **Goal:** the previous run's direct lookup interface, advancing Milestone 5
  while retaining the existing checked machine and its full runtime bound.
- **Checked increment:** new `DictionaryLookup.lean` defines
  `FramedNatLookup.encode`, `decode`, and `finEncoding` for `(query, dictionary)`
  represented as `(dictionary, [query])`. `decode_serialized` exposes the
  singleton check; `decode_encode`, `decode_reject_non_singleton`,
  `decode_encode_append_nonempty`, and `encode_injective` prove its round trip,
  shape/suffix rejection, and injectivity. `encode_length` states the exact
  bit size, including both headers and the singleton query's outer frame.
  `DictionaryLookup.lookup` is `List.idxOf`; `lookup_eq_length_iff` and
  `lookup_getElem?` give absence and present-query semantics, retaining empty
  dictionaries and repeated entries. `lookup_le_encode_length` bounds unary
  output size by complete input bits. `computableInPolyTime` reuses
  `FirstMatch.firstMemberComputableInPolyTime`'s machine, alphabet equivalences,
  and polynomial verbatim. `lookup_denseIndex` exposes the renaming interface.
- **Model and boundary:** mathlib finite TM2, Boolean input under
  `FramedNatLookup.finEncoding`, unary natural output, runtime in the entire
  input bit length. This is a semantic restriction/reindexing of the same
  encoded stream, with no uncharged preprocessing. The decoder's rejection
  lemmas do not claim machine rejection of malformed streams. Conversion
  from a tagged pair, dictionary construction/preservation, and occurrence
  traversal remain separate; no full dense-renaming runtime is asserted.
- **Files:** new module, root/audit imports, twelve audits, README, roadmap,
  theorem status, and this log.
- **Checks:** targeted module build passes 1,327 jobs; full `lake build` passes
  2,471 jobs. Eleven new audits use only `propext`, `Classical.choice`, and
  `Quot.sound`; `lookup_denseIndex` is axiom-free. All 665 axiom lists are
  standard, with four axiom-free reports. The 131-file Lean source/config scan
  finds only the existing explanatory `proof_wanted` comment. No new-module
  warnings; existing migration/deprecation warnings elsewhere remain.
  `git diff --check` passes. Full build log:
  `/tmp/lean-np-hardness-2026-10-18-build.log`.
- **Failed approaches/API discoveries:** no failed Lean proof approaches.
  Reusing the bundled fields and specializing `outputsFun` works directly;
  `simpa only` with both encoding structure literals and
  `FirstMatch.firstMember_singleton` discharges the input/output boundary.
  `List.getElem?_idxOf`, `List.idxOf_eq_length_iff`, and
  `BinaryNatLists.length_le_listWireSize` supply the semantic/size interfaces.
  `CODEX_HOME` was unset in the shell; read automation memory using the
  supplied absolute `/Users/gregb/.codex/automations/...` location.
- **Comparison evidence:** consulted sibling Coq `SourceAdapter.v` and
  `Hardness.v`, plus pinned Complexity
  [kSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/kSAT.v)
  (list-entry widths, separate semantic and extracted runtime results).
  New definitions/proofs are checked in Lean; no sibling repository edits.
- **Ending state:** verified increment prepared for commit/push on `main`;
  commit and final local/tracking/live-remote parity go in automation memory.
- **Best next experiment:** implement generic encoded-input duplication
  `a ↦ (a, a)` from `e` to `PairEncoding.finEncoding e e`, then compose with
  the checked pair-left adapter to obtain `(lookup a, a)` from one supplied
  lookup input. This would retain the dictionary without assuming a second
  caller-provided copy. Give the duplication machine its own exact linear
  run before polynomial packaging; formula traversal remains later work.

## 2026-10-19 — linear encoded-input duplication and preserving lookup

- **Starting commit:** `0cfb557b393ca8ebfadcf152d3e15742eb3509d7`, clean
  `main`. Read instructions, roadmap, theorem status, prior journal and
  automation memory. Fetch confirmed tracking parity, ahead/behind 0/0.
- **Goal:** the prior run's duplication experiment, enabling dictionary
  retention from one supplied lookup input for Milestone 5.
- **Checked increment:** new `PairDuplication.lean` supplies a four-stack
  finite TM2 routine with finite symbol-carrying labels. `copy_run` reverses
  two copies; `right_run` and `left_run` emit each in original order with
  disjoint tags. Each phase takes exactly `2n + 1` steps. `routine_exits`
  composes them in exactly `6n + 3`, retaining any output suffix;
  `outputsInTime` includes canonical empty workspace, reset, and halting.
  `computableInPolyTime` packages `a ↦ (a, a)` for every `FinEncoding`,
  including empty alphabets, with polynomial `6X + 3`.
  `retainInputComputableInPolyTime` composes duplication with the existing
  pair-left machine to compute `(f a, a)`. The specialization
  `DictionaryLookup.preservingComputableInPolyTime` returns the unary index
  alongside the exact original query and dictionary from one input.
- **Model and boundary:** finite mathlib TM2, complete encoded input length;
  duplication's output uses `PairEncoding.finEncoding e e`. Preserving
  lookup starts with `FramedNatLookup.finEncoding` and outputs a tagged pair
  of `unaryFinEncodingNat` and that original encoding. Generic checked
  composition charges duplication and pair-left execution; no preloaded
  backup or free copy is assumed. Dictionary construction, tagged-pair input
  conversion, changing the retained query, and CNF traversal remain pending.
- **Files:** new machine module; dictionary wrapper; root/audit imports and
  eight audits; README, ROADMAP, THEOREM_STATUS, and this journal.
- **Checks:** targeted build passed 1,328 jobs; full `lake build` passed
  2,472 jobs. All eight new audits and all 673 reported axiom lists use only
  `propext`, `Classical.choice`, `Quot.sound`; four other reports are axiom-free.
  The 132-file Lean/config scan finds only the existing explanatory
  `proof_wanted` comment. No new/modified-module warnings; existing migration
  warnings elsewhere remain. `git diff --check` passes. Full build log:
  `/tmp/lean-np-hardness-2026-10-19-build.log`.
- **Failed approaches/API discoveries:** existing `moveAll`/`copyAll` require
  default symbols, so used finite symbol-carrying labels instead to support
  empty alphabets without a case split. First whole-run proof expanded the
  wrong outer addition with `Function.iterate_add_apply`; parenthesize the
  remaining-phase costs together, rewrite the innermost run, then expand the
  next sum. Register `Fintype (Alphabet Γ k)` explicitly for the dependent
  stack family. `List.length_reverse` takes its list implicitly; specialize
  the phase run and simplify its reverse lengths instead of applying that
  lemma to a positional argument. These failures are resolved; no proof
  blocker remains for this scope.
- **Comparison evidence:** consulted sibling Coq `SourceAdapter.v`,
  `CompilerComplexity.v`, and `Hardness.v` (source-size and semantic/runtime
  separation), plus pinned Complexity
  [NP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/Complexity/NP.v),
  whose `red_inNP` separately charges paired verifier computation and
  transported certificate bounds. These are design comparisons only; all
  new machine proofs are checked in Lean. No sibling edits.
- **Ending state:** verified increment prepared for commit/push on `main`;
  final commit hash and local/tracking/live-remote parity go in automation
  memory.
- **Best next experiment:** convert
  `PairEncoding.finEncoding FramedNat.finEncoding FramedNatList.finEncoding`
  into `FramedNatLookup.finEncoding` with a checked linear routine: split the
  tags, prefix the framed singleton-list count to the already framed query,
  add its outer frame, then append the dictionary verbatim. Prove exact
  serialization and cost before composition with preserving lookup. This
  exposes a compositional query/dictionary interface for later traversal.

## 2026-10-20 — tagged query/dictionary conversion and preserving lookup

- **Starting commit:** `4d3f62100d7dea879d0c72213c390cbd4b714c91`, clean
  `main`. Read AGENTS, roadmap, theorem status, prior journal and automation
  memory. Fetch confirmed local/tracking parity, ahead/behind 0/0; no
  fast-forward was needed. `CODEX_HOME` is unset, so used the supplied absolute
  automation-memory path.
- **Goal:** the previous run's tagged-pair conversion experiment for
  Milestone 5, exposing independently encoded query/dictionary components.
- **Checked increment:** new `DictionaryLookupEncoding.lean` supplies a
  five-stack finite TM2. `scan_run` separates tags without dropping any
  occurrence; `dictionary_run` restores dictionary order; `query_run`
  restores and counts the query; `count_run` emits the outer unary length.
  `routine_exits` proves exact serialization with an arbitrary output suffix
  in `3q + 2d + 8` steps. `outputsInTime` includes empty workspace, reset state,
  and halt. `encode_eq` identifies the framed singleton header and target
  encoding. `computableInPolyTime` re-encodes the identity from the tagged
  `FramedNat`/`FramedNatList` pair to `FramedNatLookup` with polynomial
  `3X + 8`. `lookupComputableInPolyTime` composes conversion with direct
  lookup; `preservingLookupComputableInPolyTime` also retains the original
  tagged pair beside the unary result, charging all copying and conversion.
- **Model and boundary:** mathlib finite TM2; `q`/`d` are complete component
  bit lengths and `n = q + d` counts source symbols in `Sum Bool Bool`.
  The constant singleton header is `[true, false, true]`; adding its three
  count ticks and the outer separator takes one fixed program step.
  Canonical encodings include zero, empty dictionaries and repetitions.
  Malformed-stream rejection, dictionary construction, query updates and
  occurrence-preserving formula traversal remain separate obligations.
- **Files:** new module, root/audit imports and ten audits; README, roadmap,
  theorem status and this journal. No sibling repository changes.
- **Checks:** targeted module build passed 1,329 jobs; full `lake build`
  passed 2,473 jobs. All ten new audits and all 683 reported axiom lists use
  only `propext`, `Classical.choice`, `Quot.sound`; four other reports are
  axiom-free. The 133-file project Lean/config scan finds only the existing
  explanatory `proof_wanted` comment. No new-module warnings; existing
  migration warnings elsewhere remain. `git diff --check` passes. Build log:
  `/tmp/lean-np-hardness-2026-10-20-build.log`.
- **Failed approaches/API discoveries:** all four loop proofs and exact
  serialization checked on the first targeted build. Runtime weakening
  initially used an unqualified `evalsToInTimeMono`; its namespace is
  `MachinePrimitives`. The following wrapper simplification exposed
  `EvalsToInTime` versus `TM2OutputsInTime`; explicitly unfold
  `TM2OutputsInTime` and `FinTM2.step` in `simpa`. Both issues are resolved.
  No remaining blocker within this scope. Package builds retain the pinned
  transparency option; no ad-hoc Lean invocation was needed.
- **Comparison evidence:** read sibling Coq `SourceAdapter.v`,
  `CompilerComplexity.v` and `Hardness.v`, and pinned Complexity
  [NP.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/Complexity/NP.v).
  Its composition theorem charges the second computation through a bound on
  the first result size; paired verifier computation and certificate bounds
  remain separate. This is design guidance only, with all new evidence
  supplied by Lean declarations and the axiom audit.
- **Ending state:** verified increment prepared for commit/push on `main`;
  final commit and local/tracking/live-remote parity go in automation memory.
- **Best next experiment:** implement framed-list cons from a tagged
  `(query, dictionary)` input. Extract and increment the dictionary's binary
  list count, prepend the already framed query, and retain all existing entry
  frames. Prove serialization and runtime separately; this supplies a small
  dictionary-construction primitive before deduplication and CNF traversal.

## 2026-10-21 — linear framed successor with preserved list entries

- **Starting commit:** `8f8586b487d5f14b937783c6ca9c69e6df90beb1`, clean
  `main`. Read AGENTS, roadmap, theorem status, prior journal and automation
  memory. Fetch confirmed local/tracking parity (0/0); no fast-forward was
  needed. `CODEX_HOME` is unset; used the supplied absolute memory path.
- **Goal:** isolate the count-update component of the previous run's proposed
  framed-list cons, advancing Milestone 5 dictionary construction. Existing
  raw successor has a whole-word input contract; the needed operation must
  stop at the frame boundary and preserve all following dictionary entries.
- **Checked increment:** new `FramedSuccMachine.lean` implements one finite
  four-stack routine. `prefix_run` counts the payload length; `carry_run` and
  `copy_run` consume exactly that many bits; `restore_run` restores the
  successor payload while counting its new length; `length_run` emits the
  new prefix and halts. `routine_exits` proves exact cost `2b + 2b' + 4` for
  old/new payload lengths, arbitrary input/output suffix preservation, and
  empty workspace. `runSteps_le_frame_bound` bounds it by `2L + 4` for
  consumed frame length `L`; `frame_length_le` bounds growth by two bits.
  `natural_exits` agrees with natural successor, including zero and carry
  overflow. `listCount_exits` retains every entry frame and trailing input
  while emitting the incremented header separately. `outputsInTime` checks
  canonical cleanup/reset/halt; `computableInPolyTime` packages successor
  under `FramedNat.finEncoding` with polynomial `2X + 4`.
- **Model and boundary:** mathlib finite TM2, Boolean stacks, complete framed
  input bit length. Runtime does not depend on the numerical count or either
  preserved suffix. The standalone function has canonical framed inputs;
  malformed-stream rejection is not asserted. The list specialization does
  not insert an entry or reassemble a list. Tagged-pair cons, deduplicated
  dictionary construction, query updates and full CNF traversal remain open.
- **Files:** new machine module, root/audit imports and twelve audits; README,
  ROADMAP, THEOREM_STATUS and this journal. No sibling repository changes.
- **Checks:** targeted build passed 1,281 jobs; full `lake build` passed
  2,474 jobs. All twelve new audits and all 695 reported axiom lists use only
  `propext`, `Classical.choice`, `Quot.sound`; four other reports are axiom-free.
  The 134-file Lean/config scan finds only the existing explanatory
  `proof_wanted` comment. No new-module warnings; pre-existing warnings in
  other modules remain. `git diff --check` passes. Full build log:
  `/tmp/lean-np-hardness-2026-10-21-build.log`.
- **Failed approaches/API discoveries:** `prefix_false` initially left a
  function-update equality; `funext k; cases k <;> rfl` closes it. In the
  prefix induction, generic `simp` did not commute a new tick past a
  replicated list. An attempted reverse `List.cons_append` rewrite targeted
  an absent form: the goal already had `(true :: replicate n true) ++ count`.
  Rewriting with `← List.replicate_succ`, `List.replicate_succ'`, then
  `List.append_assoc` and `List.singleton_append` resolves it. Removed two
  unused `held` simp arguments. All other phase, whole-run, and polynomial
  proofs checked without changes; no remaining blocker in this scope.
- **Comparison evidence:** read sibling Coq `SourceAdapter.v` and
  `CompilerComplexity.v`, plus pinned Complexity
  [kSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/kSAT.v).
  They preserve list occurrences and separate semantics from extracted time
  bounds; the sibling's natural-index size inequalities depend on its source
  encoding. Here count updates are bounded in framed binary bits, proved in
  Lean. Coq remains comparison evidence only.
- **Ending state:** verified increment ready for commit/push on `main`;
  final commit hash and local/tracking/live-remote parity are recorded in
  automation memory.
- **Best next experiment:** implement tagged-pair list cons by splitting the
  query and dictionary, using this count kernel on the dictionary header,
  then assembling `newHeader ++ framedQuery ++ oldEntryFrames`. Lift the
  routine into a larger stack layout while preserving the query; account
  explicitly for header storage and all order-restoration passes. First prove
  exact serialization and occurrence preservation, then package the runtime.


## 2026-10-22 — routine stack extension and framed-list cons kernel

- **Starting commit:** `a4d237fed38b7815bc63c336488cc1caa6b512fc`, clean
  `main`. Read AGENTS, roadmap, theorem status, prior journal and automation
  memory. Fetch confirmed local/tracking parity (0/0); no fast-forward was
  needed. `CODEX_HOME` is unset; used the supplied absolute memory path.
- **Goal:** advance the previous tagged-pair cons experiment by proving
  query-preserving count update and complete list reassembly. The existing
  routine combinators share a fixed stack layout, so first supplied a reusable
  stack-extension simulation instead of duplicating the successor program.
- **Checked increment:** `MachineRoutineExtension.lean` defines the disjoint
  alphabet/contents embedding and statement/configuration lifts.
  `extendStmt_stepAux`, `extend_step`, `extend_run` and `extend_exits` preserve
  arbitrary extra stack contents with unchanged exact costs, labels and
  finite state. No inhabitedness or finiteness of the extras is needed for
  the simulation. `FramedListCons.lean` specializes it to a fifth query stack.
  `count_exits` preserves that query; `assemble_exits` stores the header,
  restores the body, restores the query, then emits the header using six
  transfers. Exact assembly cost is `4h + 4b + 4q + 6` for new-header/body/query
  lengths. `routine_exits` outputs exactly the full encoding of `x :: xs`,
  retaining all repetitions and clearing every non-output stack.
  `runSteps_le` separately bounds the combined routine by `6(q + d) + 18`.
- **Model and boundary:** finite-control mathlib TM2 routine on five Boolean
  stacks; `q` and `d` measure complete framed query and dictionary bits.
  Query and dictionary are supplied on distinct stacks, with workspace and
  output initially empty. This is not yet a canonical single-input machine
  witness: tagged-input loading, reset/packaging, malformed-stream rejection,
  deduplicated dictionary construction and full renaming remain separate.
- **Files:** two new modules, root/audit imports and ten audits; README,
  ROADMAP, THEOREM_STATUS and this journal. No sibling repository edits.
- **Checks:** targeted extension build passed 1,268 jobs; targeted cons build
  passed 1,284; full `lake build` passed 2,476. All 704 nonempty axiom reports
  use only `propext`, `Classical.choice`, `Quot.sound`; five more reports are
  axiom-free. All ten new audits pass. The 136-file Lean/config scan finds
  only the existing explanatory `proof_wanted` comment. No new-module
  warnings; pre-existing warnings elsewhere remain. `git diff --check`
  passes. Full log: `/tmp/lean-np-hardness-2026-10-22-build.log`.
- **Failed approaches/API discoveries:** return types for the generic
  alphabet extension need explicit `(Γ := Γ)`; inference cannot recover the
  source family from the body. Recursive `extendStmt` calls inside its own
  definition already specialize section parameter `Δ`; passing it again
  causes a type mismatch. Supply the concrete `Alphabet` and its finite
  instances explicitly for `moveAll`; otherwise dependent `id` inference
  incorrectly tries to identify source/destination stacks. Unfold routine
  aliases before converting transfer contracts; finish stack equalities by
  function extensionality and cases on the sum index. `private macro` is not
  valid here; use `local macro`. `simp` cannot refold a definition using a
  reverse modifier; unfold `BinaryNatLists.encodeNat` consistently for the
  linear bound. These issues are resolved; no proof blocker in this scope.
- **Comparison evidence:** read sibling Coq `SourceAdapter.v` and
  `CompilerComplexity.v`, and pinned Complexity
  [kSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/kSAT.v).
  They preserve list occurrences and separate semantic contracts from
  extracted runtime bounds. This informed the decomposition only; all new
  evidence is checked in Lean with the binary framed size measure.
- **Ending state:** verified increment ready to commit/push on `main`;
  final hash and local/tracking/live-remote parity are recorded in automation
  memory and the run report.
- **Best next experiment:** extend the cons layout with a tagged input stack.
  Scan into reversed query/dictionary stacks, then restore each via the empty
  work stack using four `moveAll` passes. This should cost `5n + 5` for
  `n = q + d` (one-step scan plus four transfers). Compose with `routine_exits`
  and prove canonical reset/halting through `toMachine_outputsInTime`, aiming
  for a standalone tagged-pair cons witness with bound `11n + 23`. Prove the
  loading cost and serialization before claiming that polynomial wrapper.

## 2026-10-23 — linear tagged-input framed-list cons

- **Starting commit:** `304ef1e6c319b441045e7c8099aa7d7569e44474`, clean
  `main`. Read instructions, roadmap, theorem status, prior journal and
  automation memory. Fetch confirmed tracking parity (0/0); no fast-forward
  was needed. `CODEX_HOME` is unset; used the supplied absolute memory path.
- **Goal:** finish the prior run's tagged-input loading and canonical cons
  packaging experiment for Milestone 5.
- **Checked increment:** new `TaggedFramedListCons.lean` extends the five-stack
  cons layout with one tagged input stack. `scan_run` processes arbitrary tag
  order in exactly `n + 1` steps, retaining all occurrences and arbitrary
  untouched stacks. It puts reversed query/dictionary bits directly on the
  kernel's initially empty count/work stacks. `restore_exits` restores each
  component with one `moveAll` pass; `load_exits` proves exact `3n + 3` loading
  for arbitrary component words, including empty words. `routine_exits`
  composes loading with the existing cons kernel and emits precisely
  `encodeNatList (x :: xs)`, retaining repetitions. `runSteps_le` proves the
  separate `9n + 21` bound; `outputsInTime` includes canonical empty workspace,
  reset control and halting. `computableInPolyTime` packages cons from the
  tagged `FramedNat`/`FramedNatList` pair to `FramedNatList`, with `9X + 21`.
- **Model and boundary:** six-stack finite mathlib TM2; `n` counts original
  tagged symbols, equal to complete query bits plus complete dictionary bits.
  No component or backup is preloaded. Canonical inputs cover zero, empty
  lists and repetitions. Malformed-stream rejection, deduplicated dictionary
  construction, query updates and full dense renaming remain separate.
- **Files:** new module, root/audit imports and seven audits; README, ROADMAP,
  THEOREM_STATUS and this journal. No sibling repository edits.
- **Checks:** targeted build passed 1,286 jobs; full `lake build` passed
  2,477 jobs. All seven new audits and all 711 nonempty axiom reports use only
  `propext`, `Classical.choice`, `Quot.sound`; five additional reports are
  axiom-free. The 137-file Lean/config scan finds only the pre-existing
  explanatory `proof_wanted` comment. No new-module warnings; existing
  warnings elsewhere remain. `git diff --check` passes. Build log:
  `/tmp/lean-np-hardness-2026-10-23-build.log`.
- **Approach/API discoveries:** inspection showed the count/work stacks could
  receive reversed components directly, eliminating the prior proposal's two
  extra transfers. Thus the checked loading/total bounds are `3n + 3` and
  `9n + 21`, rather than the previously proposed `5n + 5` / `11n + 23`.
  Inline `simpa only [...] using scan_run ...` did not simplify projections
  or lengths under the inferred configuration type, even after changing the
  goal to explicit `cfg` form. Binding the specialized run first and applying
  `simp only [...] at run` resolved the mismatch. All other proofs checked on
  the first build. No unresolved proof blocker in this increment.
- **Comparison evidence:** read sibling Coq `SourceAdapter.v` and
  `CompilerComplexity.v`, the installed Undecidability `L/Datatypes/Lists.v`
  (`size_list_cons` charges an encoding-specific constant), and pinned
  Complexity [kSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/kSAT.v).
  List occurrence preservation and separate semantic/size/runtime contracts
  guide the decomposition; the Coq costs are not transferred to the framed
  binary model. All new evidence is checked in Lean.
- **Ending state:** verified increment prepared for commit/push on `main`;
  final hash and local/tracking/live-remote parity go in automation memory.
- **Best next experiment:** conditional cons for dictionary insertion: retain
  `(x, xs)` during membership lookup, return `xs` if present and `x :: xs`
  otherwise, charging lookup and copying. Establish the tail-first fold's
  agreement with `List.dedup` (rightmost occurrences) before formula traversal;
  keep formula occurrences unchanged and prove the encoded-size bound.

## 2026-10-24 — ordered dictionary construction semantics and bit bounds

- **Starting commit:** `db3de6f014cccdfea27cf0ea7f19377bf37efc67`, clean
  `main`. Read instructions, roadmap/status, prior journal and automation
  memory; fetch confirmed tracking parity (0/0), with no fast-forward needed.
  `CODEX_HOME` is unset; used the supplied absolute automation-memory path.
- **Goal:** isolate and check the prior experiment's conditional insertion,
  tail-first deduplication order and encoded-size invariant for Milestone 5,
  before implementing its machine loop.
- **Checked increment:** new `DictionaryConstruction.lean` defines executable
  `insert`, `extend` (a right fold into a seed), and `build`. `insert_eq_lookup`
  selects cons precisely on the checked lookup's dictionary-length sentinel.
  `mem_insert` / `mem_extend` characterize support; `suffix_extend` preserves
  the entire seed verbatim, even when it contains repetitions.
  `extend_eq_dedup_append` identifies the exact result for a duplicate-free
  seed; `build_eq_dedup` recovers `List.dedup`'s rightmost-occurrence order and
  `build_vars` agrees with the dictionary already used by dense CNF renaming.
  `extend_sublist` and the separate `nodup_*` results cover seeded invariants.
- **Size layer:** added `BinaryNatLists.listWireSize_le_of_sublist` and
  `encodeNatList_length_le_of_sublist`, using binary count-size monotonicity
  and nonnegative payload sums. `extend_encode_length_le` and
  `build_encode_length_le` bound the complete framed result by the concatenated
  input / original list encoding. `Formula.vars_encode_length_le` and
  `variableDictionary_encode_length_le` give `3n + 1` bits for original binary
  formula size `n`, independent of the largest variable's numeric value.
- **Boundary/files:** only the auxiliary dictionary is deduplicated; no
  formula occurrence is removed. This increment supplies executable semantics
  and output-size bounds, not an insertion/fold TM2 or runtime theorem. Full
  dense renaming remains pending. Changed the new module, `BinaryNatLists`,
  root/audit imports and fifteen audits, README, ROADMAP, THEOREM_STATUS and
  this journal. No sibling repository edits.
- **Checks:** targeted build passed 1,329 jobs; full `lake build` passed
  2,478. All fifteen new audits and all 726 nonempty reports use only
  `propext`, `Classical.choice`, `Quot.sound`; five further reports are
  axiom-free. Four new audits need no `Classical.choice`. The 138-file
  Lean/config scan finds only the pre-existing explanatory `proof_wanted`
  comment. No new/modified-module warnings; existing warnings elsewhere
  remain. `git diff --check` passes. Build log:
  `/tmp/lean-np-hardness-2026-10-24-build.log`.
- **Failed approaches/API discoveries:** rewriting `lookup_eq_length_iff`
  directly inside `ite` fails with a dependent `Decidable` motive mismatch;
  `simp only` with that unspecialized theorem makes no progress. Specialize
  the iff to `(query, dictionary)`, split on membership, then derive equality
  or inequality of the index before simplifying. `List.IsSuffix.refl` is not
  available; `simp` proves the reflexive suffix case, and `List.suffix_cons`
  plus transitivity proves preservation. `List.dedup_cons'` matches the
  tail-first insertion definition directly; sublist mapping followed by
  `sum_le_sum` with nonnegative summands gives the payload bound. These issues
  are resolved; no remaining proof blocker in this scope.
- **Comparison evidence:** reread sibling Coq `SourceAdapter.v` (exact-width
  clauses retain repetitions) and `CompilerComplexity.v` (separate semantic,
  runtime and output-size contracts), and pinned Complexity
  [kSAT.v](https://github.com/uds-psl/coq-library-complexity/blob/14b5f413d2fb7adecde79c5451b483f9a1af59a8/theories/NP/SAT/kSAT.v).
  Its numeric-variable-versus-encoded-size estimates are encoding-specific
  and are not imported into our binary model. All new evidence is Lean.
- **Ending state:** verified increment ready to commit/push on `main`; final
  commit and local/tracking/live-remote parity are recorded in automation memory
  and the run report.
- **Best next experiment:** implement Boolean membership on the tagged
  `(query, dictionary)` input by flattening canonical tags to the existing
  `FramedNatListQuery` format, then compose
  `CanonicalMembership.computableInPolyTime` and input retention. This avoids
  converting the dictionary-length sentinel merely to select an insertion
  branch. Follow with a Boolean-controlled retain-dictionary/cons dispatcher;
  charge flattening, copying, selection, and cleanup before packaging insertion.
  The seeded fold and size invariants above are ready for subsequent traversal.

## 2026-10-25 — tagged Boolean membership with retained input

- **Starting commit:** `b2c24881398960989da50ab770fd4817ed18d303`, clean
  `main`. Read AGENTS, roadmap/status, prior journal and automation memory;
  fetch confirmed tracking parity (0/0), with no fast-forward needed.
  `CODEX_HOME` is unset; used the supplied absolute automation-memory path.
- **Goal:** complete the prior run's Boolean-membership preprocessing route
  for Milestone 5, retaining the original tagged pair for later insertion.
- **Checked increment:** new `TaggedMembership.lean` uses two `moveAll`
  routines on three finite TM2 stacks. `routine_exits` removes tags from an
  arbitrary stream while preserving payload order, every occurrence and an
  output suffix in exactly `4n + 2` steps. `outputsInTime` includes empty
  workspace, reset and halt. `encode_eq` identifies the canonical result as
  `FramedNatListQuery.encode`; `encode_length` proves unchanged full length.
  `computableInPolyTime` packages identity re-encoding with `4X + 2`.
  `membershipComputableInPolyTime` composes it with the checked Boolean
  membership machine; `preservingMembershipComputableInPolyTime` also retains
  the original query/dictionary pair, with all copying charged.
  `DictionaryConstruction.insert_eq_membership` supplies the separate semantic
  contract selecting unchanged dictionary on true and cons on false.
- **Model/boundary:** `n` counts original tagged symbols, equal to the complete
  framed query and dictionary bit lengths combined. Conversion alone is
  linear; membership/retention use the generic checked composition bounds.
  No preloaded component or backup is assumed. Zero, empty dictionaries and
  repetitions are covered. Conditional insertion, its seeded fold, full dense
  renaming and machine rejection of malformed streams remain separate.
- **Files:** new module; DictionaryConstruction; root/audit imports and eight
  audits; README, ROADMAP, THEOREM_STATUS and this journal. No sibling edits.
- **Checks:** targeted build passed 1,308 jobs; full `lake build` passed
  2,479. Seven new audits use only `propext`, `Classical.choice`, `Quot.sound`;
  the branch contract uses only `propext`, `Quot.sound`. All 734 nonempty axiom
  reports use only these standard axioms, with five further axiom-free reports.
  The 139-file Lean/config scan finds only the existing explanatory
  `proof_wanted` comment. No new/modified-module warnings; existing warnings
  elsewhere remain. `git diff --check` passes. Full build log:
  `/tmp/lean-np-hardness-2026-10-25-build.log`.
- **Approach/API discoveries:** `moveAll_exits` maps and reverses in exactly
  `2n + 1`; composing two transfers with `seq_exits` gives `4n + 2` without
  a new scan dispatcher. `Sum.elim id id` erases the shared Boolean tags, and
  `List.map_map` checks canonical serialization directly. All new proofs passed
  their first build; no unresolved proof blocker in this scope.
- **Comparison evidence:** read sibling Coq `SourceAdapter.v` and
  `CompilerComplexity.v`, plus the installed Undecidability
  `L/Datatypes/List/List_in.v` in its `_opam` tree. `list_in_decb_iff` and
  `list_in_decb_iff'` separate Boolean outcomes from `list_in_decb_time` and
  `term_list_in_decb`; this guides the interface decomposition only. Its
  lambda-calculus costs are not transferred to the Lean bit/TM2 model.
- **Ending state:** verified increment ready for commit/push on `main`;
  final commit and local/tracking/live-remote parity go in automation memory
  and the run report.
- **Best next experiment:** consume the Boolean and retained tagged pair in a
  finite branch dispatcher: true returns the existing dictionary, false
  invokes the checked framed-list cons. Prove input loading, both branch
  runs, cleanup and a common polynomial bound before composing this with
  `preservingMembershipComputableInPolyTime` to package conditional insertion.


## 2026-10-26 — polynomial-time conditional dictionary insertion

- **Starting commit:** `49a70705e7d1bd3d717ebb991519f05ceeae69d8`, clean
  `main`. Read AGENTS, roadmap/status, prior journal and automation memory;
  fetch confirmed tracking parity (0/0), with no fast-forward needed.
  `CODEX_HOME` is unset; used the supplied absolute automation-memory path.
- **Goal:** finish the prior run's Boolean-controlled dictionary-return/cons
  dispatcher and compose it with membership to implement one insertion.
- **Checked increment:** new `DictionaryInsertMachine.lean` reuses the tagged
  cons loader and kernel. `KeepDictionary.routine_exits` projects arbitrary
  component words in exactly `5q + 7d + 6` steps, retaining the dictionary in
  original order. `load_exits` removes outer right tags while retaining every
  inner tag and bit in exactly `4m + 2` steps for inner pair length `m`.
  `branch_exits` checks true/projection and false/cons. `routine_exits` joins
  these phases under the existing finite `dispatch`, counting its one-step
  pop. `runSteps_le` and `outputsInTime` give `13n + 24` for the eight-stack
  selector, with `n = q + d + 1` the entire nested tagged input length,
  including the Boolean. Workspace cleanup, reset and final halt are included.
- **Packaging/boundary:** `selectComputableInPolyTime` packages that linear
  selector; `computableInPolyTime` composes it with
  `TaggedMembership.preservingMembershipComputableInPolyTime`, using
  `DictionaryConstruction.insert_eq_membership` for separate semantic
  identification. The full insertion charges membership, copying and selection
  in the original tagged query/dictionary size via the checked composition
  polynomial. The linear bound belongs to selection alone. Zero, empty
  dictionaries and repeated entries are covered, with all existing dictionary
  occurrences retained. Seeded folding, machine rejection of malformed inputs,
  and full dense-renaming runtime remain separate.
- **Files:** new machine module, root/audit imports and nine audits; README,
  ROADMAP, THEOREM_STATUS and this journal. No sibling repository edits.
- **Checks:** targeted build passed 1,338 jobs; full `lake build` passed 2,480.
  All nine new audits and all 743 nonempty reports use only `propext`,
  `Classical.choice`, `Quot.sound`; five further reports are axiom-free.
  The 140-file Lean/config scan finds only the existing explanatory
  `proof_wanted` comment. No new-module warnings; existing warnings elsewhere
  remain. `git diff --check` passes. Full build log:
  `/tmp/lean-np-hardness-2026-10-26-build.log`.
- **Failed approaches/API discoveries:** inferred `Fintype` for the new
  dependent extra-stack alphabet failed until `ExtendedAlphabet` and
  `ExtraAlphabet` were unfolded; dispatch also needs an explicit
  `DecidableEq` instance for the input alphabet. Applying `dispatch_exits`
  without the stack alphabet and unfolded exact cost failed to unify its
  conclusion with `routine.Exits ... (runSteps ...)`; `(Γ := Alphabet)` plus
  `unfold routine runSteps` resolves it. The successful proof reuses
  `seq_exits`, `extend_exits`, and `dispatch_exits` instead of duplicating
  statement/run lifting. Removed unused simp arguments and replaced deprecated
  `if_true`/`if_false` with `ite_true`/`ite_false`. No unresolved blocker.
- **Comparison evidence:** reread sibling Coq `SourceAdapter.v` (exact-width
  clauses retain repetitions), `CompilerComplexity.v` (distinct semantic,
  runtime and size contracts), and installed Undecidability
  `_opam/lib/coq/user-contrib/Undecidability/L/Datatypes/List/List_in.v`.
  Its `list_in_decb_iff`/`list_in_decb_iff'` and `term_list_in_decb` separate
  Boolean branch semantics from runtime. This is comparison evidence only;
  its lambda-calculus costs and numeric-size estimates are not Lean evidence.
- **Ending state:** verified increment prepared for commit/push on `main`;
  final commit and local/tracking/live-remote parity go in automation memory
  and the run report.
- **Best next experiment:** implement the seeded dictionary fold. First
  isolate a framed-list traversal/accumulator interface retaining unread
  values while invoking insertion. Process the source tail first (for example
  by reversing frame order, without reversing bits within a frame) and prove
  agreement with `DictionaryConstruction.extend`. Use `extend_sublist` and
  `extend_encode_length_le` to bound every intermediate dictionary by the
  original values plus seed before summing insertion costs. Do not substitute
  a head-first fold, which changes the required rightmost-occurrence order.


## 2026-10-27 — linear reversal of intact frame bodies

- **Starting commit:** `b0d73257d54ed6005062c85e581c5a07ab4f9bf7`, clean
  `main`. Read AGENTS, roadmap/status, prior journal and automation memory;
  fetch confirmed tracking parity (0/0), so no fast-forward was needed.
  `CODEX_HOME` is unset; used the supplied absolute automation-memory path.
- **Goal:** isolate the frame-order reversal needed for the pending tail-first
  dictionary fold, without reversing payload bits or changing occurrence order
  inside the future dictionary construction.
- **Checked increment:** new `FrameMoveMachine.lean` has a four-stack finite
  routine with prefix/copy/restore/length phases. `routine_exits` transfers one
  complete frame above an arbitrary output suffix in exactly `4b + 4 = 2L + 2`
  steps for payload/frame lengths `b`/`L`, preserving arbitrary unread input
  and clearing both work stacks. `natural_exits` specializes the contract.
  New `FrameReverseMachine.lean` uses the existing `loop` and `loop_exits` to
  repeat this same finite routine over an isolated body. `routine_exits`
  preserves each payload and repeated frame, reverses frame order, retains
  the output suffix, and empties workspace. `runSteps_eq` counts exactly
  `2B + 3m + 1` steps for body bits `B` and frame count `m`; `runSteps_le`
  gives `5B + 1`. `output_length` proves no size growth, `natural_body_exits`
  covers natural encodings, and `outputsInTime` includes reset and final halt.
  `DictionaryConstruction.extend_eq_foldl_reverse` separately identifies
  insertion over reversed values with the required tail-first fold semantics.
- **Boundary:** the reversal input is a complete isolated frame body, without
  a list-count header or arbitrary input suffix. The single-frame kernel does
  preserve an arbitrary input suffix. Empty bodies, empty payloads/zero and
  repetitions are covered. List-header separation, seeded insertion traversal,
  malformed-input rejection and full dense-renaming runtime remain pending.
- **Files:** two new modules; DictionaryConstruction; root/audit imports and
  fourteen audits; README, ROADMAP, THEOREM_STATUS and this journal. No sibling
  repository edits.
- **Checks:** targeted module/audit build passed 2,480 jobs; full `lake build`
  passed 2,482. All fourteen new audits contain only standard axioms: eleven
  use `propext`, `Classical.choice`, `Quot.sound`, two omit choice, and the
  output-length theorem uses only `propext`. All 757 nonempty axiom reports
  contain only those three standard axioms; five further reports are axiom-free.
  The 142-file Lean/config scan finds only the existing explanatory
  `proof_wanted` comment. New/modified modules have no warnings; existing
  warnings elsewhere remain. `git diff --check` passes. Full build log:
  `/tmp/lean-np-hardness-2026-10-27-build.log`.
- **Failed approaches/API discoveries:** the loop invariant is unread
  `drop i` plus frame-reversed `take i`, leaving payload bits untouched.
  `List.drop_eq_getElem_cons`, `List.take_add_one` and
  `List.getElem?_eq_getElem` expose one iteration; simplification also needs
  `flatMap_nil`/`nil_append` after reversing a singleton. `List.take_succ`
  is deprecated; `List.reverse_map` does not exist (rewrite backward with
  `List.map_reverse`). Plain simplification did not identify the function
  argument of `flatMap` with `BinaryNatLists.encodeNat`; an explicit
  function equality proved by `rfl` closes the natural-body interface.
  Import `MachineRun` explicitly for `evalsToInTimeMono`.
  No unresolved proof blocker in this scope.
- **Comparison evidence:** read sibling Coq `SourceAdapter.v` and
  `CompilerComplexity.v`, and installed Undecidability
  `_opam/lib/coq/user-contrib/Undecidability/L/Datatypes/List/List_fold.v`.
  Its `fold_left_time` and `fold_right_time` track changing accumulators and
  separate fold semantics from per-step costs. That decomposition guides the
  future seeded loop only; neither lambda-calculus costs nor numeric-variable
  size estimates are imported into the Lean bit/TM2 model.
- **Ending state:** verified increment ready for commit/push on `main`;
  final commit and local/tracking/live-remote parity go in automation memory
  and the run report.
- **Best next experiment:** separate the full framed-list count header into
  a retained stack, leaving an isolated body, then lift `FrameReverse.routine`
  with `extend_exits` so that it preserves the header and seed. Use the
  reversed body to supply one intact query at a time to insertion; retain
  unread frames across the insertion machine. Prove agreement using
  `extend_eq_foldl_reverse`, and bound intermediate dictionaries with
  `extend_sublist`/`extend_encode_length_le` before summing insertion costs.

## 2026-10-28 — full framed-list reversal with retained-seed preparation

- **Starting commit:** `c3bfbed095a375ca090bcdc889e87e0877e161c5`, clean
  `main`. Read AGENTS, roadmap/status, prior journal and automation memory;
  fetch confirmed tracking parity (0/0), with no fast-forward needed.
  `CODEX_HOME` is unset; used the supplied absolute automation-memory path.
- **Goal:** separate the full list header and reverse the isolated body while
  retaining the seed, as proposed by the prior run. Also reattach the same
  header to expose the resulting complete-list reversal as a reusable function.
- **Checked increment:** new `FramedListReverseMachine.lean` extends the
  existing four-stack frame routines with header/seed stacks.
  `splitHeader_exits` separates an intact frame, preserving arbitrary unread
  input and seed, in exactly `6H + 4` steps for header length `H`.
  `reverseBody_exits` preserves both extra stacks and an output suffix.
  `prepare_exits` consumes a complete framed natural list and leaves its
  unchanged header and reversed body on separate stacks, with empty workspace
  and untouched seed. Its exact cost is `6H + 2B + 3m + 5`, bounded by
  `6n + 5` for body length `B`, entry count `m`, and full source size `n = H + B`.
  `assemble_exits` reattaches the header in `4H + 2` steps; `routine_exits`
  proves the complete reversed-list encoding in `10H + 2B + 3m + 7` steps.
  `output_length` separately proves unchanged encoded size. `outputsInTime`
  includes empty workspace, reset and halt; `computableInPolyTime` packages
  reversal under `FramedNatList.finEncoding` with polynomial `10X + 7`.
- **Boundary/files:** empty lists, zero and repeated values are covered;
  arbitrary seed contents survive verbatim. Complete input must be an isolated
  well-formed list; only the single-header contract preserves an arbitrary
  unread suffix. Seed loading, the insertion fold, malformed-input rejection
  and full dense-renaming runtime remain separate. Changed the new module,
  root/audit imports and ten audits, README, ROADMAP, THEOREM_STATUS and this
  journal. No sibling edits.
- **Checks:** targeted module/audit build passed 2,481 jobs; full `lake build`
  passed 2,483. All ten new audits and all 767 nonempty reports use only
  `propext`, `Classical.choice`, `Quot.sound`; five reports are axiom-free.
  The 143-file Lean/config scan finds only the pre-existing explanatory
  `proof_wanted` comment. No new-module warnings; existing warnings elsewhere
  remain. `git diff --check` passes. Full build log:
  `/tmp/lean-np-hardness-2026-10-28-build.log`.
- **Failed approaches/API discoveries:** additive associativity/commutativity
  simplification did not combine the numerical constants in exact sequence
  costs, and a rewrite through a local header alias did not match the target.
  `convert ... using 1`, followed by optional targeted simplification, `rfl`
  for definitionally equal routine/stack expressions and `omega` for cost
  equalities resolves this. Unguarded `simp`/`dsimp` reported no progress on
  already reduced goals; sending all residual goals directly to `omega` failed
  on non-arithmetic definitional equalities. These failures are resolved.
  Existing `extend_exits`, `moveAll_exits` and `seq_exits` suffice without a
  new simulation dispatcher; every additional header transfer is charged.
- **Comparison evidence:** read sibling Coq `SourceAdapter.v` and
  `CompilerComplexity.v`, and installed Undecidability
  `_opam/lib/coq/user-contrib/Undecidability/L/Datatypes/List/List_fold.v`.
  Its `fold_left_time`/`fold_right_time` track the evolving accumulator and
  reinforce the separation of order semantics and runtime. This guides the
  next fold interface only; no Coq proof or lambda-calculus cost is Lean evidence.
- **Ending state:** verified increment ready for commit/push on `main`;
  final commit and local/tracking/live-remote parity go in automation memory
  and the run report.
- **Best next experiment:** from `prepare_exits`, move one intact frame from
  the reversed body into a tagged `(query, dictionary)` input, preserving the
  unread frames and stored count while invoking insertion. Isolate this
  one-entry adapter before the full loop. Prove agreement with
  `extend_eq_foldl_reverse` and bound each updated dictionary with
  `extend_sublist`/`extend_encode_length_le` before summing insertion costs.

## 2026-10-29 — retained-stream input adapter for dictionary insertion

- **Starting commit:** `d8012e2a55624aa05ae21ad5d566f53fee590aab`, clean
  `main`. Read AGENTS, roadmap/status, prior journal and automation memory;
  fetch confirmed tracking parity (0/0), with no fast-forward needed.
  `CODEX_HOME` is unset; used the supplied absolute automation-memory path.
- **Goal:** implement the one-entry input adapter proposed by the prior run,
  preserving unread frames and the original header while preparing the tagged
  query/dictionary word consumed by the checked insertion machine.
- **Checked increment:** new `DictionaryInsertInput.lean` extends the previous
  six-stack layout with one tagged stack. `extract_exits` retains arbitrary
  unread stream, header, dictionary and tagged suffix. `serialize_exits`
  orders and tags arbitrary component words in exactly `4q + 4d + 4` steps;
  `routine_exits` includes extraction in `6q + 4d + 6`, for full framed
  query/dictionary lengths. `natural_head_exits` produces exactly
  `DictionaryInsert.pairWord`; `runSteps_le` gives `6N + 6` in tagged-pair
  length. `returnBody_exits` transfers the reversed body onto the input stack
  in `4B + 2`. `prepare_exits` combines this with the prior reversal, retaining
  the seed and original header in exactly `6H + 6B + 3m + 7` steps;
  `prepareSteps_le` bounds it by `10n + 7` in full source bits.
  `prepare_head_exits` combines preparation and the first last-occurrence
  query with exact summed cost, retaining every remaining reversed frame.
- **Boundary/files:** these are routine exit contracts with finite control;
  the adapter serializes the dictionary onto the tagged stack, consuming its
  former seed-stack contents. It does not yet invoke insertion, return the
  updated dictionary, decrement the retained header or iterate the fold.
  Zero, empty dictionaries, repetitions, and empty-source preparation are
  covered. Malformed-input rejection and full dense-renaming runtime remain
  separate. Updated root/audit imports, nine audits, README, ROADMAP,
  THEOREM_STATUS and this journal. No sibling edits.
- **Checks:** targeted module/audit build passed 2,482 jobs; full `lake build`
  passed 2,484. All nine new audits and all 776 nonempty reports use only
  `propext`, `Classical.choice`, `Quot.sound`; five reports are axiom-free.
  The 144-file Lean/config scan finds only the existing explanatory
  `proof_wanted` comment. No new-module warnings; existing warnings elsewhere
  remain. `git diff --check` passes. Full build log:
  `/tmp/lean-np-hardness-2026-10-29-build.log`.
- **Failed approaches/API discoveries:** nested `extend_exits` with `simpa`
  reported `Type mismatch: After simplification` despite matching displayed
  stack expressions. Explicit source alphabet and `convert ... using 1`,
  followed by simplification and `rfl` on residual definitional equalities,
  close this. Transfer proofs need stack abbreviations unfolded before
  simplifying lengths, then `FrameMove.contents` unfolded again after stack
  case splits. A tactic macro with nested bullets failed with
  `unexpected token '·'; expected ')'`; flat constructor cases resolve it.
  No unresolved proof blocker in this scope. Existing `extend_exits`,
  `moveAll_exits` and `seq_exits` suffice; no additional dispatcher was needed.
- **Comparison evidence:** reread sibling Coq `SourceAdapter.v`,
  `CompilerComplexity.v`, and installed Undecidability
  `_opam/lib/coq/user-contrib/Undecidability/L/Datatypes/List/List_fold.v`.
  `fold_left_time` charges each call against its current accumulator; this
  motivates preserving the unread stream separately while serializing the
  current dictionary. Coq proof terms and lambda-calculus costs remain design
  comparison only, never Lean evidence or binary/TM2 runtime bounds.
- **Ending state:** verified increment ready for commit/push on `main`;
  final commit and local/tracking/live-remote parity go in automation memory
  and the run report.
- **Best next experiment:** lift the full
  `DictionaryInsert.computableInPolyTime` machine (not just its selector)
  into a layout retaining unread frames and the original header. Bridge the
  tagged adapter output to that machine's input alphabet and return its
  canonical framed result to the seed stack, charging each transfer and the
  supplied polynomial. Prove this one-entry insertion contract before looping;
  use `extend_eq_foldl_reverse` and intermediate `extend_encode_length_le`
  bounds when summing calls. Keep the original header distinct from a remaining
  count if using an empty-stream loop.


## 2026-10-30 — retained-stream call to the full insertion machine

- **Starting commit:** `32648145a06046b0eb42a55212bcdbb0553a5971`, clean
  `main`. Read AGENTS, roadmap/status, prior journal and automation memory;
  fetch confirmed 0/0 tracking parity, so no fast-forward was needed.
  `CODEX_HOME` is unset; used the supplied absolute automation-memory path.
- **Goal:** invoke the complete checked insertion machine from the prepared
  tagged pair, preserving unread frames and the original count header, then
  return its result to the seed/dictionary stack with all transfers charged.
- **Checked increment:** `MachineRoutineCall.lean` adds `ofMachine`,
  `ofMachine_exits`, and `ofMachine_extended_exits`: a bounded canonical
  computation becomes an exact routine exit within the same bound, preserving
  arbitrary caller stacks. `DictionaryInsertCall.lean` extends the previous
  caller layout with tagged scratch and all private insertion-machine stacks.
  `load_exits` transfers the prepared pair in order through the actual input
  alphabet equivalence in exactly `4N + 2` steps. `invoke_exits` calls the
  complete supplied insertion program at its original polynomial bound.
  `returnResult_exits` converts/returns the canonical framed result in exactly
  `4M + 2` steps and clears all private stacks and scratch. `routine_exits`
  sums both transfers and the actual invocation steps. The independent
  `output_length_le` proves `M ≤ N + 2`, including count-header growth;
  `bounded_exits` yields `P(N) + 8N + 12` in original tagged-pair length `N`.
  `checked_exits` instantiates `DictionaryInsert.computableInPolyTime`, so
  membership and retained-input copying are included, not just selection.
- **Boundary/files:** the input is the prepared canonical pair on its caller
  stack. Unread input and the original header survive verbatim; zero, empty
  dictionaries and repeated values are covered. The previous frame-extraction
  and serialization routine still needs lifting into the new caller layout
  before composing/iterating it. The seeded fold, malformed-input rejection
  and full dense-renaming runtime remain separate. Updated both new modules,
  root/audit imports, nine audits, README, ROADMAP, THEOREM_STATUS and this
  journal. No sibling edits.
- **Checks:** targeted module/audit build passed 2,484 jobs; full `lake build`
  passed 2,486. All nine new audits and all 785 nonempty reports use only
  `propext`, `Classical.choice`, `Quot.sound`; five reports are axiom-free.
  The 146-file Lean/config scan finds only the pre-existing explanatory
  `proof_wanted` comment. No new-module warnings; existing warnings elsewhere
  remain. `git diff --check` passes. Full build log:
  `/tmp/lean-np-hardness-2026-10-30-build.log`.
- **Failed approaches/API discoveries:** `FinTM2` does not register its label
  and state finiteness fields for automatic inference here; explicitly pass
  `tm.ΛFin` and `tm.σFin` to `ofMachine`. `EvalsToInTime.steps`,
  `steps_le_m`, and `evals_in_steps` supply the exact exit directly, with no
  new dispatcher or simulation proof. A `private` binder hit a reserved-token
  parse error; use `machineStacks`. Caller-stack Fintype instances need
  explicit instances, including `Fintype.ofEquiv Bool c.outputAlphabet.symm`
  for private output. In transfer proofs, split the nested caller sum all the
  way to its concrete constructors before dependent-update simplification;
  unfold caller contents and normalize mapped alphabet round trips. Explicit
  `convert` goal counts changed after definitional reduction, so redundant
  bullets were removed. A second length simplification reported `simp made
  no progress`; the first simplification already normalized the lengths and
  `omega` closes the bound. All failures are resolved in this scope.
- **Comparison evidence:** read sibling Coq `SourceAdapter.v`,
  `CompilerComplexity.v`, and installed Undecidability
  `_opam/lib/coq/user-contrib/Undecidability/L/Datatypes/List/List_fold.v`.
  The evolving-accumulator `fold_left_time` reinforces charging each insertion
  against its current dictionary size. Their source/size/runtime separation
  guides the interface only; Coq terms and lambda-calculus costs are not
  Lean proof evidence or TM2 runtime bounds.
- **Ending state:** verified increment ready for commit/push on `main`;
  final commit and local/tracking/live-remote parity go in automation memory
  and the run report.
- **Best next experiment:** lift `DictionaryInsertInput.routine` into the
  right-hand caller summand of `DictionaryInsertCall.Alphabet`, preserving
  empty private stacks and tagged scratch, then compose `natural_head_exits`
  with `checked_exits`. A right-summand routine extension or checked stack
  reindexing should reuse the existing statement/run simulation. Prove one
  raw-frame-to-updated-seed contract before the empty-stream loop; use
  `extend_eq_foldl_reverse` for order and `extend_encode_length_le` for
  intermediate dictionary sizes. Keep the original header unchanged.

## 2026-10-31 — complete dictionary insertion from a framed stream

- **Starting commit:** `46ad4f08ef5547f43b2fd7d814bad3f6866b786b`, clean
  `main`. Read AGENTS, roadmap/status, prior journal and automation memory;
  fetch confirmed 0/0 tracking parity, so no fast-forward was needed.
  Used the supplied absolute automation-memory path because `CODEX_HOME`
  is unset. No automation settings changed.
- **Goal:** lift the frame-input adapter into the full insertion caller layout
  and compose one raw-frame-to-updated-seed step, as proposed by the last run.
- **Checked increment:** `MachineRoutineRightExtension.lean` supplies
  `extendedStacks_update_right`, `extendRightStmt_stepAux`, `extendRight_step`,
  `extendRight_run`, and `extendRight_exits`. The right-summand embedding
  preserves arbitrary left-hand contents, the original finite control and
  exact step count. `DictionaryInsertStep.lean` lifts extraction/serialization
  with `loadFrame_exits`, retaining arbitrary private-machine stacks and
  scratch. `routine_exits` composes it with the full insertion call and records
  the exact phase sum; `bounded_exits` gives `P(N) + 14N + 18` in combined
  framed query/dictionary length `N`. `checked_exits` instantiates the complete
  checked insertion witness, including membership/copying. The unread stream
  and original header survive verbatim; all private stacks and workspace
  clear. `prepare_exits` lifts full-source reversal/preparation at unchanged
  cost, and `prepare_head_exits` checks the first insertion of the last source
  occurrence, with every remaining reversed frame and the header retained.
- **Boundary/files:** these are canonical-input routine exits, covering zero,
  empty dictionaries and repeated values. Existing dictionary entries retain
  their order and multiplicity through `DictionaryConstruction.insert`.
  The seeded loop, malformed-input rejection and full dense-renaming runtime
  remain separate. Added two modules, root/audit imports and eleven audits;
  updated README, ROADMAP, THEOREM_STATUS and this journal. No sibling edits.
- **Checks:** targeted module build passed 1,346 jobs; audit build passed 2,486;
  full `lake build` passed 2,488. Four new audits use `propext` and `Quot.sound`,
  seven additionally use `Classical.choice`. All 796 nonempty reports use
  only those standard axioms; five further reports are axiom-free. The
  148-file Lean/config scan finds only the existing explanatory `proof_wanted`
  comment. No new-module warnings; existing warnings elsewhere remain.
  `git diff --check` passes. Full log:
  `/tmp/lean-np-hardness-2026-10-31-build.log`.
- **Failed approaches/API discoveries:** a standalone `lake env lean` check
  did not apply the package's existing
  `backward.isDefEq.respectTransparency=false` option: dependent stack updates
  remained unsolved and `rw` reported a non-type-correct target under implicit
  transparency. The unchanged source passes `lake build`, which applies the
  configured option; no proof relaxation or new compiler option was added.
  Use the package build for these checks (or explicitly pass its existing
  option to a standalone invocation). The right-summand simulation mirrors
  the checked left-summand proof; no control dispatcher or physical stack
  permutation is needed. Both nested extension contracts compose directly
  with `exact`, and `seq_exits` adds phase costs without transition overhead.
  No unresolved proof blocker in this scope.
- **Comparison evidence:** read sibling Coq `SourceAdapter.v`,
  `CompilerComplexity.v`, and installed Undecidability
  `_opam/lib/coq/user-contrib/Undecidability/L/Datatypes/List/List_fold.v`.
  Its `fold_left_time` charges calls at the changing accumulator; this guides
  the next seeded-loop cost recurrence. Coq's numeric-variable size estimates
  and lambda-calculus costs are not imported into Lean's binary/TM2 model.
  Coq terms remain comparison only, never Lean proof evidence.
- **Ending state:** verified increment ready for commit/push on `main`;
  final hash and local/tracking/live-remote parity go in automation memory
  and the run report.
- **Best next experiment:** wrap `DictionaryInsertStep.routine` in `loop` on
  the caller's input stack, using empty-stream termination on the isolated
  reversed body. Prove the evolving dictionary is
  `foldl (fun seed query => insert query seed)` of the processed prefix, then
  use `extend_eq_foldl_reverse` for tail-first semantics. Bound every query
  plus intermediate dictionary with `extend_sublist`/`extend_encode_length_le`
  before summing the insertion polynomial and loop tests. Keep the original
  header unchanged; it is not the remaining-entry counter. Lift and compose
  `prepare_exits` once the loop contract is checked.

## 2026-11-01 — seeded dictionary folding with a polynomial routine bound

- **Starting commit:** `c086dd6c47bb0816c95d00e1a1ed59fc2017704a`, clean
  `main`. Read AGENTS, roadmap/status, prior journal and automation memory;
  fetched upstream and confirmed 0/0 tracking parity. No fast-forward needed.
  Used the supplied absolute automation-memory path; no schedule changes.
- **Goal:** iterate the previous complete insertion step over the isolated
  reversed frame body, preserving tail-first order and charging the changing
  accumulator size.
- **Checked increment:** added `DictionaryFold.lean`. `routine_exits` proves
  stream-order `foldl` for one fixed finite TM2 loop, including zero and
  repeated entries, with unchanged header and empty private stacks/scratch.
  `cost` is an evolving-accumulator upper-bound recurrence, charging each
  insertion and all loop tests, including the final empty test. The independent
  `pair_length_le_budget` and `budget_insert_le` bound calls by unread frame
  bits plus current dictionary bits plus two count-header growth bits per
  remaining entry. `cost_le` sums the calls at that initial budget.
  `prepared_exits` composes complete-source reversal/preparation with the loop
  and proves exactly `DictionaryConstruction.extend`; `dedup_exits` gives
  `List.dedup` from the encoded empty seed. Arbitrary seed repetitions survive.
  `length_le_inputSize`, `budget_reverse_le` and `prepared_cost_le` give the
  bound `n * (Q(3n) + 1) + 10n + 8`, with full source-plus-seed bits `n` and
  `Q(X) = P(X) + 14X + 18`. `bounded_exits` exposes this polynomial routine
  contract; `checked_exits` uses the full checked insertion machine.
- **Boundary/files:** source and seed are supplied on separate stacks. The
  original header remains; canonical single-input loading, final header
  cleanup, standalone polynomial-time function packaging, malformed-input
  rejection and full dense renaming remain separate. Added root/audit imports
  and eleven audits; updated README, ROADMAP, THEOREM_STATUS and this journal.
  No sibling edits.
- **Checks:** targeted module/audit build passed 2,487 jobs; full `lake build`
  passed 2,489. All eleven new audits and all 807 nonempty reports use only
  `propext`, `Classical.choice`, `Quot.sound`; five reports are axiom-free.
  The 149-file Lean/config scan finds only the pre-existing explanatory
  `proof_wanted` comment. No new-module warnings; existing warnings elsewhere
  remain. `git diff --check` passes. Logs:
  `/tmp/lean-np-hardness-2026-11-01-audit.log` and
  `/tmp/lean-np-hardness-2026-11-01-build.log`.
- **Failed approaches/API discoveries:** applying `contents` to the loop's
  stack index initially supplied the index as the optional `work` argument
  (`Application type mismatch ... expected optParam (List Bool) []`); specify
  `(work := [])` before applying the resulting stack function. `nlinarith`
  was unavailable under these explicit imports (`unknown tactic`); expanding
  `Nat.add_mul`/`Nat.one_mul` leaves only linear arithmetic for `omega`.
  Polynomial monotonicity leaves lambda-wrapped evaluations that `omega`
  treated as separate atoms (`omega could not prove the goal`); `dsimp only`
  on the derived inequalities resolves both cost proofs. All failures resolved.
  `loop_exitsLE_cons` permits direct list induction with a generalized seed;
  no indexed prefix state or new dispatcher is required. Existing output growth
  `M <= N + 2` yields a decreasing budget and avoids a larger sublist/permutation
  proof for intermediate dictionaries. Package build options were retained.
- **Comparison evidence:** read sibling Coq `SourceAdapter.v`,
  `CompilerComplexity.v`, and installed Undecidability
  `_opam/lib/coq/user-contrib/Undecidability/L/Datatypes/List/List_fold.v`.
  Its `fold_left_time` recurrence charges the current accumulator; the new Lean
  recurrence follows that decomposition but uses checked TM2 call/test costs.
  Coq terms and lambda-calculus costs remain comparison only, never Lean proof
  evidence or binary/TM2 runtime bounds.
- **Ending state:** verified increment ready for commit/push on `main`; final
  hash and local/tracking/live-remote parity go in automation memory and report.
- **Best next experiment:** package standalone dictionary construction first:
  initialize the encoded empty seed with `pushList`, run `preparedRoutine`,
  drain the retained original header, and apply `toMachine_outputsInTime_le`
  with the dictionary stack as output. Charge initialization/cleanup and
  substitute source bits plus the constant empty-seed size into the polynomial.
  Prove `FramedNatList` polynomial-time `DictionaryConstruction.build` before
  adding a tagged source/seed loader for the more general seeded function.

## 2026-11-04 — standalone polynomial-time dictionary construction

- **Starting commit:** `f4bc9e00b52ff8a8fa0cefd982dea06fed79aca0`, clean
  generated `work` branch. Verified repository origin and fetched `main`;
  ancestry and identical heads allowed creating tracking `main` while retaining
  `work`. No concurrent Lean/Lake process or upstream advance was observed.
  Read AGENTS, roadmap/status, prior journal and the initially absent run memory.
- **Preparation:** explicit authorization covered isolated exact-pinned setup.
  All nine manifest revisions were fetched into this checkout's own `.lake`;
  Lean 4.35.0 and Lake 5.0.0-src+eb6cafb came from the existing absolute runtime.
  Common archive-cache pins matched before reuse. The shared guarded runner
  enforced two Lean threads, 2 GiB disk reserve, 12 GiB process-group RSS and
  30-minute command timeout. Baseline `lake build` passed 2,489 jobs; all
  dependency HEADs and tracked sources verified, with unchanged toolchain,
  manifest and Lake options. No shared helper, sibling workspace, schedule,
  security setting or published environment was changed.
- **Goal/result:** added `DictionaryBuildMachine.lean`.
  `DictionaryBuild.seedRoutine_exits` initializes the encoded empty seed in
  one TM2 step; `cleanup_exits` drains the retained header in `2H + 1` steps,
  preserving the computed dictionary. `routine_exits` composes these with
  the checked seeded fold. `inputSize_empty` identifies the seed's one-bit
  overhead; `runSteps_le` gives `F(n + 1) + 2n + 2` in full source bits,
  where `F` is the seeded-fold polynomial. `outputsInTime` checks canonical
  input/output, empty workspace, reset and halt. `computableInPolyTime` now
  computes `DictionaryConstruction.build` under `FramedNatList.finEncoding`.
  Rightmost-occurrence semantics reuse the existing construction specification;
  general seeded packaging and full dense renaming remain separate.
- **Checks/files:** added root/audit imports and seven audits; updated README,
  ROADMAP, THEOREM_STATUS and this journal. Final `lake build` passes 2,490
  jobs. All seven new and all 814 nonempty axiom reports use only `propext`,
  `Classical.choice`, `Quot.sound`; five reports are axiom-free. The 150-file
  Lean/config scan finds only the existing explanatory `proof_wanted` comment.
  No new-module warnings; `git diff --check` passes. Logs are
  `/tmp/np-baseline-20261104.log` and `/tmp/np-final-build-20261104.log`.
- **Failed approaches/API discoveries:** `initialize` is a reserved Lean
  command, so the seed routine is named `seedRoutine`. For canonical-stack
  equalities, unfold `computer` and `toMachine` before splitting nested sums;
  otherwise updates retain opaque input/output stack projections. `drain_exits`
  costs `2H + 1` (pop and test), while a constant `pushList` costs one TM2
  statement. Supply `c.tm.kFin` when packaging the arbitrary insertion witness.
  These issues were resolved without changing package options or proof standards.
- **Comparison evidence:** read sibling Coq `SourceAdapter.v` and
  `CompilerComplexity.v`, including its separate runtime/size packaging.
  The installed `List_fold.v` was absent, so retrieved release `1.0.1+8.16`
  separately at `/tmp/np-coq-comparison-v1.0.1+8.16/List_fold.v`; the archive
  matches the opam SHA-256
  `96febb4482b41810782dca089144b1bffcb91ab1975dc9e312efacf3bf2e4371`.
  Its fold recurrence charges the evolving accumulator and wrapper overhead.
  Coq terms and lambda-calculus costs remain comparison only, not Lean evidence.
- **Ending state:** verified increment ready for ordinary commit/push on
  tracking `main`; exact commit and local/tracking/live parity go in run memory
  and the final report. Generated `work` remains at the starting commit.
- **Best next experiment:** add a tagged `(source, seed)` loader into the
  existing fold layout, preserving arbitrary seed repetitions. Compose it
  with `DictionaryFold.bounded_exits` and header cleanup, charging loading
  and final cleanup in the original tagged-pair length. Keep formula traversal
  and malformed-input rejection as separate obligations.


## 2026-11-04 — tagged seeded dictionary construction (saved-schedule test)

- **Starting commit:** `0e4999fe5f4418e9a6f40eea428e6aa902d72b57`, clean
  generated `work` branch. Verified `solresol/lean-np-hardness`, fetched live
  `origin/main` and checked ancestry/equal heads before creating tracking
  `main`; preserved `work`. No concurrent research process or remote advance
  was observed. Read AGENTS, roadmap/status and prior journal entries. The
  run memory was absent in this fresh snapshot, so created it without assuming
  that the previous task's caches or local memory survived.
- **Preparation:** followed managed Cloud runtime and saved Start instructions,
  with the explicit target-scoped preparation authorization. Restored all nine
  exact manifest revisions into this checkout's own `.lake`, checked clean
  dependency sources and common archive-cache pins, and reused 2,325 cached
  dependency artifacts. Absolute Lean 4.35.0 (`eb6cafb`) / Lake
  `5.0.0-src+eb6cafb` and elan 4.2.4 were verified. Toolchain, manifest and
  Lake options remained unchanged. The existing `prepare.py` guarded runner
  enforced two Lean threads, 2 GiB disk reserve, 12 GiB process-group RSS and
  a 30-minute command limit. No shared helper, sibling repository, schedule
  or published environment was changed; no additional worker was started.
- **Checked increment:** new `DictionaryExtendMachine.lean`.
  `DictionaryExtend.scan_run` separates arbitrary tag order into reversed
  source/seed buffers in exactly `n + 1` steps. Reusing the empty count/header
  stacks avoids extra stacks and transfers; `restore_exits` / `load_exits`
  give exactly `3n + 3` for arbitrary component words, including empty words.
  `pairWord_length` identifies the tagged size with full framed source-plus-
  seed bits. `routine_exits` composes loading, `DictionaryFold.bounded_exits`
  and existing header cleanup. `runSteps_le` gives `F(n) + 5n + 4` in original
  tagged input length, where `F` is the checked seeded-fold polynomial.
  `outputsInTime` checks canonical halt, reset and empty workspace.
  `computableInPolyTime` packages `(values, seed) ↦ extend values seed` under
  the tagged pair of `FramedNatList.finEncoding`, retaining arbitrary seed
  repetitions with no `Nodup` hypothesis. Semantic correctness, encoded size,
  and runtime remain distinct; this does not complete full dense renaming.
- **Files/checks:** added root/audit imports and eight audits; updated README,
  ROADMAP and current THEOREM_STATUS boundaries, preserving historical audit
  notes. Targeted build passed 1,349 jobs; full `lake build` passed 2,491.
  All eight new and all 822 nonempty axiom reports use only `propext`,
  `Classical.choice`, `Quot.sound`; five reports are axiom-free. The 151-file
  Lean/config scan finds only the pre-existing explanatory `proof_wanted`
  comment. No new-module warnings; existing warnings elsewhere remain.
  `git diff --check` passes. Commands (after sourcing runtime `env.sh`):
  `python3 /tmp/np-run-20261104.py build LeanNPHardness.DictionaryExtendMachine`
  and `python3 /tmp/np-run-20261104.py build`; these call the absolute pinned
  Lake through the shared guarded runner. Full build includes `Audit.lean`'s
  `#print axioms` checks. Final log:
  `/tmp/np-schedule-test-full-build-20261104.log`; scoped readiness evidence:
  `/tmp/np-readiness-schedule-test-20261104.json`.
- **Failed approaches/API discoveries:** initial targeted elaboration needed
  an explicit `Fintype (Alphabet c (headerStack c))` instance (definitionally
  Boolean) for `moveAll`; the subsequent conversion errors were cascading
  from that missing instance. The composed cost equality needed
  `DictionaryFold.inputSize` unfolded before `omega` could identify the sum
  of component lengths. Both resolved without changing package options.
  Initial/fixed logs: `/tmp/np-extend-target-20261104.log` and
  `/tmp/np-extend-target-fixed-20261104.log`.
- **Comparison evidence:** read Coq `SourceAdapter.v` and
  `CompilerComplexity.v` read-only, including separate time/size packaging.
  The installed `List_fold.v` was missing, so obtained pinned Undecidability
  `1.0.1+8.16` outside siblings at
  `/tmp/np-coq-comparison-v1.0.1+8.16/List_fold.v` (read-only). Verified its
  release archive against opam SHA-256
  `96febb4482b41810782dca089144b1bffcb91ab1975dc9e312efacf3bf2e4371`.
  Its accumulator-sensitive fold recurrence and wrapper overhead guide the
  decomposition only; Coq terms and lambda-calculus costs are not Lean evidence.
- **Ending state:** verified increment ready for ordinary commit/push on
  tracking `main`; exact commit and local/tracking/live equality are recorded
  in run memory and the final report. Generated `work` remains at the starting
  commit. Actual model/reasoning effort were not exposed by the runtime.
- **Best next experiment:** begin occurrence-preserving formula traversal:
  turn one packed literal frame into a framed variable, reusing
  `PackedLiteral.tail_encode_toNat` while charging reframing and transfers.
  Then assemble the full framed `Formula.vars` stream and compose it with
  `DictionaryBuild.computableInPolyTime`. Retained-query replacement and
  complete dense renaming, as well as malformed-stream rejection, remain
  separately named obligations.


## 2026-11-04 — framed variable extraction from packed literals (daily run)

- **Starting commit:** `0515386d784de4090c3f92f7e4d09ce916c66d09`.
  Verified the discovered `solresol/lean-np-hardness` origin, clean generated
  `work`, live `origin/main` equality and recent commits before establishing
  tracking `main`; preserved `work`. No concurrent Lean research process or
  remote advance was observed. The controller separately checked worker overlap.
  Read AGENTS, ROADMAP, THEOREM_STATUS and fetched AUTOMATION_LOG. Fresh local
  memory and `.lake` were absent; created memory without assuming prior caches
  survived. The live roadmap agrees with the prior suggested literal adapter.
- **Preparation:** read the managed Cloud runtime skill, its networking guide
  and saved START instructions; sourced shared runtime `env.sh`. Installed
  nine exact manifest dependencies into this target's own `.lake`, verified
  their URLs, revisions and clean sources, and reused 2,325 existing archive
  artifacts after checking shared-cache common pins. Verified elan 4.2.4,
  absolute Lean 4.35.0 (`eb6cafb`) and Lake `5.0.0-src+eb6cafb`.
  Toolchain, manifest and Lake options are unchanged. The `prepare.py` runner
  primitives enforce two Lean threads, 2 GiB reserve, 12 GiB process-group RSS
  and a 30-minute command limit. No sibling edits, extra workers, schedule
  changes, environment publication or Raksasa access occurred. GPT-6 Astra
  with xhigh reasoning was requested; actual settings were not exposed.
- **Checked increment:** added `LiteralVariableMachine.lean` and the reusable
  `FrameMove.payloadRoutine` / `payload_exits` API. The latter reframes an
  already-counted payload in exactly `3b + 3` steps. `FramedLiteral.finEncoding`
  supplies the exact standalone CNF literal frame and checked decoder round
  trip. `LiteralVariable.header_exits` reads the prefix and discards a low bit
  only within the counted payload, taking `b + 2` steps; positive zero's empty
  payload cannot consume the next input frame. `routine_exits` composes header
  handling with reframing, taking `b + 3(b - 1) + 5` steps (natural subtraction).
  `literal_exits` reuses `PackedLiteral.tail_encode_toNat` to identify exactly
  the framed variable, preserving arbitrary unread-input/output suffixes and
  emptying workspace. `runSteps_le` gives `2L + 3` in complete literal-frame
  bits; `output_length_le` proves no encoded-size growth. `outputsInTime` and
  `computableInPolyTime` include reset/halt and package `CNF.Literal.var` with
  polynomial `2X + 3`. One invocation emits one variable frame; no formula
  traversal, malformed-stream rejection or new hardness theorem is claimed.
- **Files/checks:** added root/audit imports and ten audits; updated README,
  ROADMAP and THEOREM_STATUS, retaining historical notes. Targeted build passed
  1,318 jobs; full `lake build` passed 2,492. All ten new and all 832 nonempty
  axiom reports use only `propext`, `Classical.choice`, `Quot.sound`; five more
  are axiom-free. `runSteps_le` uses only `propext` and `Quot.sound`. The
  152-file source/config scan finds only the existing explanatory
  `proof_wanted` comment. No new/modified-module warnings; existing warnings
  elsewhere remain. Full build log: `/tmp/np-literal-full-build-20261104.log`;
  scoped pin/dependency evidence: `/tmp/np-literal-readiness-20261104.json`.
  Commands after sourcing runtime `env.sh`:
  `python3 /tmp/np-run-20261104.py build LeanNPHardness.LiteralVariableMachine`
  and `python3 /tmp/np-run-20261104.py build`. Both use absolute pinned Lake
  with the shared resource guard. Full build includes all `#print axioms`.
- **Failed attempts/useful APIs:** the first target build exposed only an
  arithmetic elaboration goal after `convert` and a qualified constructor
  name through an abbreviation (`Stack.input`). Replaced the cost conversion
  with an explicit equality proved by `omega`, and used the original
  `FrameMove.Stack` constructor namespace. The fixed target and full builds
  pass. `seq_exits` adds routine costs without an extra transition step;
  `toMachine_outputsInTime` includes reset/halt in the routine's last step.
  Existing `copy_run`, `restore_run`, and `length_run` yield the reusable
  counted-payload proof without copying the frame-move implementation.
- **Comparison evidence:** read sibling Coq `SourceAdapter.v` and
  `CompilerComplexity.v` read-only. Its literal variable is a pair projection;
  the runtime recurrences still charge each visited literal and wrapper.
  Its representation and lambda-calculus costs are design comparison only.
  Lean's packed binary frame requires the independently checked stripping,
  reframing and bit-length bounds above. No additional Coq source was needed.
- **Ending state:** verified increment ready for ordinary commit and push on
  tracking `main`; exact resulting hash and local/tracking/live equality go
  in run memory and the final report. Generated `work` remains at the starting
  commit. Remote Lean CI is expected on push and remains a separate check.
- **Best next experiment:** instantiate `Routines.loop_exits` with
  `LiteralVariable.routine` on an isolated literal-body stream, following
  `FrameReverse.routine_exits`. Prove the output is the reverse sequence of
  framed variables, retaining all repetitions, with a sum of per-frame costs
  plus every loop test. Then restore source order and handle counted clause
  and formula boundaries to produce framed `Formula.vars`, before composing
  with `DictionaryBuild.computableInPolyTime`. Do not apply an exhaustion loop
  directly to a stream that still contains clause/formula count headers.

## 2026-11-05 22:00 UTC — isolated literal-body variable traversal (daily run)

- **Starting commit:** `91b5127c06d22da82c9ed10b72de510478310988`.
  Read AGENTS, ROADMAP, THEOREM_STATUS and fetched AUTOMATION_LOG. Verified
  `solresol/lean-np-hardness`, repository ID `1311652678`, clean generated
  `work`, and local/live `origin/main` equality. Preserved `work` and established
  tracking `main` at the same commit. No other local Lean research process was
  present; the controller separately checked worker overlap. Fresh local memory
  and target `.lake` were absent. Used the fetched journal for continuity and
  created run memory without assuming earlier task files survived.
- **Preparation:** read the managed Cloud runtime skill/networking guide and
  saved START instructions; sourced shared runtime `env.sh`. The shared
  checker passed. Installed all nine exact manifest dependencies into this
  target's own `.lake`, verified URLs, revisions and clean tracked sources,
  matched all shared archive pins and reused 2,325 already-cached artifacts.
  Scoped checks verified elan 4.2.4, absolute Lean 4.35.0 (`eb6cafb`) and Lake
  `5.0.0-src+eb6cafb`, unchanged toolchain/manifest/Lake configuration hashes
  and representative imports. All costly commands used `prepare.py`'s guarded
  runner with two Lean threads, 2 GiB disk reserve, 12 GiB process-group RSS and
  a 30-minute command limit. No pin upgrades, sibling edits, extra workers,
  schedule changes, shared environment publication or Raksasa access occurred.
  Requested GPT-6 Astra/xhigh; actual model/settings are not exposed.
- **Checked increment:** added `LiteralBodyMachine.lean`.
  `LiteralBody.routine_exits` instantiates `Routines.loop_exits` with the checked
  single-frame `LiteralVariable.routine`, using unread suffix and processed
  reverse-prefix stack invariants. It consumes an isolated body, emits one
  tail-payload frame per input frame, retains an arbitrary output suffix and
  clears input/workspace. `literal_body_exits` specializes this to exactly the
  framed variables in reverse literal-occurrence order, including repetitions
  and both signs of zero. `runSteps_eq_sum` gives the sum of all extraction
  costs plus one test per frame and the final empty test.
  `runSteps_le_size_count` bounds it by `2B + 4m + 1` for original body bits `B`
  and frame count `m`; `runSteps_le` gives `6B + 1`. `output_length_le` and
  `literal_output_length_le` prove no output growth. `outputsInTime` packages
  canonical output with empty workspace, reset and halt within the same bound.
  The input contract excludes count headers and trailing input. No full
  formula traversal, standalone body encoding, malformed-input rejection,
  full dense renaming or new hardness transfer is claimed.
- **Files/checks:** added root/audit imports and eight audits; updated README,
  ROADMAP and THEOREM_STATUS. Targeted build passed 1,319 jobs; full `lake build`
  passed 2,493. Seven new audits use only `propext`, `Classical.choice`,
  `Quot.sound`; the generic output-length bound uses `propext`, `Quot.sound`.
  All 840 nonempty reports use only standard axioms; five more are axiom-free.
  The 153-file Lean/config scan finds only the pre-existing explanatory
  `proof_wanted` comment. No new-module warnings; existing warnings elsewhere
  remain. `git diff --check` passes. Evidence:
  `/tmp/np-readiness-20261105.json`, `/tmp/np-body-target-20261105-fixed.log`,
  `/tmp/np-body-full-20261105.log`, `/tmp/np-body-source-scan-20261105.txt`.
  Commands after sourcing runtime `env.sh`:
  `python3 /tmp/np-run-20261105.py build LeanNPHardness.LiteralBodyMachine`
  and `python3 /tmp/np-run-20261105.py build`.
- **Failed approach/API discovery:** the first targeted build rejected
  `simp only [← BinaryNatLists.encodeNat]`: the simplifier cannot refold a
  definition by name. Unfolding `BinaryNatLists.encodeNat` forward on both
  sides resolves all three specialization goals. The generic indexed loop
  and its exact cost/size proofs checked without changes. No unfinished
  proofs or alternative assumptions were introduced.
- **Comparison evidence:** read sibling Coq `theories/SourceAdapter.v` and
  `theories/CompilerComplexity.v` read-only. The former represents a variable
  as a pair projection and explicitly retains repeated literals; the latter's
  clause recurrences charge each visited literal and recursive tail. These
  are design comparison only: the new Lean body proof independently checks
  binary framing, every loop test and exact TM2 execution. No missing Coq
  dependency source was needed.
- **Publication state:** the verified increment is ready for a single
  fast-forward commit on tracking `main`. Initial Git fetch/remote checks
  succeeded, but a later refresh failed with `could not read Username for
  'https://github.com'`; the environment then reported offline connectivity.
  The connected GitHub app still verifies this repository and push access,
  and its live ref remained at the starting commit. Publication will use that
  connector with exact local/remote tree comparison, a single-parent commit
  and an expected-old-head, non-forced ref update. Resulting commit hash,
  confirmed local/tracking/live equality or any blocker are recorded in run
  memory and the final report. Remote CI remains a separate, unchecked result.
- **Best next experiment:** restore source order by composing this isolated
  extraction with the existing complete-frame reversal routine, charging
  every transfer. Then handle counted clause/formula boundaries to produce
  framed `Formula.vars`, before composing with `DictionaryBuild`.
  Do not run an exhaustion loop across a count header or trailing clause.
  Retained-query replacement and full dense renaming remain separate targets.

## 2026-11-07 22:00 UTC — ordered literal-body variable traversal (daily run)

- **Starting commit:** `f8e86bc314e2d0a2546937cf004e2ea4188b9b0a`.
  Read AGENTS, ROADMAP, THEOREM_STATUS and fetched AUTOMATION_LOG. Verified
  the `solresol/lean-np-hardness` origin, clean generated `work`, sole worktree,
  recent commits and live `origin/main` equality before establishing tracking
  `main`; preserved `work` at the starting commit. No concurrent local Lean
  research process was present; the coordinator checked overlapping cloud
  tasks. Restored local memory and target `.lake` were absent, so continuity
  came from the fetched journal; created run memory without assuming prior
  task files survived. Goal: restore the prior isolated variable-body result
  to source order, charging all transfers.
- **Preparation:** read the managed Cloud runtime skill, its networking and
  package-installation guides, and saved START instructions; sourced shared
  runtime `env.sh`. The mandatory full command
  `source /workspace/shared/theorem-provers/runtime/env.sh && source /workspace/shared/theorem-provers/env.sh && python3 /workspace/shared/theorem-provers/check.py`
  passed with exit 0 for thesis, Littlewood and Scholz. The restored Scholz
  receipt was present; this task did not repair or publish the environment.
  Installed all nine exact manifest dependencies into this target's own
  `.lake`, verified their URLs, revisions and clean tracked sources, matched
  all common archive pins and reused 2,325 cached artifacts without downloads.
  Verified elan 4.2.4, absolute Lean 4.35.0 (`eb6cafb`) and Lake
  `5.0.0-src+eb6cafb`. Toolchain, manifest and Lake options are unchanged.
  Costly commands use `prepare.py`'s guarded runner with two Lean threads,
  2 GiB reserve, 12 GiB process-group RSS and a 30-minute command limit.
  Requested GPT-6 Astra/xhigh; actual model/reasoning settings are not exposed.
- **Checked increment:** added `OrderedLiteralBodyMachine.lean`.
  `returnBody_exits` moves an arbitrary body back to input in original bit
  order through the empty count stack in exactly `4V + 2` steps.
  `routine_exits` composes the checked extraction loop, both transfers and
  complete-frame reversal on the same four stacks. `literal_body_exits`
  emits one framed variable per literal in original occurrence order,
  retaining repetitions and both signs of zero. `runSteps_eq` gives extraction
  cost plus `6V + 3m + 3` in output bits `V` and literal count `m`;
  `runSteps_le` bounds all phases by `15B + 4` in original body bits `B`.
  `output_length_le` / `literal_output_length_le` prove no growth separately.
  `outputsInTime` checks canonical ordered output, empty workspace, reset and
  halt. Input must be an isolated body with all other stacks initially empty.
  No counted formula traversal, standalone body encoding, malformed-input
  rejection, full dense-renaming runtime or new hardness transfer is claimed.
- **Files/checks:** added root/audit imports and eight audits; updated README,
  ROADMAP and THEOREM_STATUS while retaining historical notes. Targeted build
  passed 1,322 jobs; final full `lake build` passed 2,494. Seven new audits use
  only `propext`, `Classical.choice`, `Quot.sound`; the generic size bound uses
  `propext`, `Quot.sound`. All 848 nonempty reports use only standard axioms;
  five further reports are axiom-free. The 154-file Lean/config scan finds
  only the pre-existing explanatory `proof_wanted` comment. The final new
  module has no warnings; existing warnings elsewhere remain.
  Commands after sourcing runtime `env.sh`:
  `python3 /tmp/np-run-20261107.py build LeanNPHardness.OrderedLiteralBodyMachine`
  and `python3 /tmp/np-run-20261107.py build`. Full build includes all audits.
  Evidence: `/tmp/np-readiness-20261107.json`,
  `/tmp/np-ordered-body-full-20261107.log`,
  `/tmp/np-ordered-body-audits-20261107.json`, and
  `/tmp/np-ordered-body-source-scan-20261107.txt`. `git diff --check` passes.
- **Failed approaches/API discoveries:** the first target build used the
  nonexistent `List.reverse_map`; the actual reverse-map rewrite is
  `← List.map_reverse`. The exact-cost simplification also needed
  `List.map_map` after `List.length_flatMap` before `omega` could identify the
  two output-size sums. The fixed target passed; one unused simp argument
  was then removed and the full build passed without new-module warnings.
  `seq_exits` composes the phase costs without an extra transition, and the
  two `moveAll_exits` calls charge `4V + 2`, including both empty tests.
- **Comparison evidence:** read sibling Coq `SourceAdapter.v` and
  `CompilerComplexity.v` read-only. Their pair projection and per-literal
  recurrence remain design references only. Missing pinned Undecidability
  `1.0.1+8.16` list sources were obtained in the separate read-only directory
  `/tmp/np-coq-comparison-20261107`, with archive SHA-256
  `96febb4482b41810782dca089144b1bffcb91ab1975dc9e312efacf3bf2e4371`
  verified against its opam metadata. `List_basics.termT_rev_append` /
  `termT_rev`, `rev_concat_rev` and `Lists.size_rev` separate order restoration,
  runtime and size. Their lambda-calculus costs are not Lean evidence; the
  new TM2 proofs independently charge every bit transfer and frame reversal.
- **Ending state:** verified coherent increment ready for ordinary commit
  and fast-forward push on tracking `main`; exact resulting commit and
  local/tracking/live equality are recorded in run memory and the final
  report. No schedules, credentials, shared configuration, sibling sources
  or Raksasa were accessed for mutation. Remote CI is a separate check.
- **Best next experiment:** build a counted clause adapter that reads its
  literal-count header, extracts exactly that many literal frames, and
  retains the arbitrary unread clause/formula suffix. Inspect
  `SatVerify.readLen_exits` as a counted-traversal template, explicitly
  accounting for its different symbol alphabet. Then restore variable-frame
  order, assemble framed `Formula.vars` and compose with `DictionaryBuild`.
  Never apply the exhaustion loop across a count header or trailing clause.

## 2026-11-08 22:00 UTC — counted literal-body boundary (daily run)

- **Starting commit:** `e72f6cf5d1521e689ac4055511a185da027e57f8`.
  Read AGENTS, ROADMAP, THEOREM_STATUS and fetched AUTOMATION_LOG. Verified
  the `solresol/lean-np-hardness` origin, clean generated `work`, sole worktree,
  recent commits, ancestry and live `origin/main` equality before establishing
  tracking `main`; preserved `work` at the starting commit. No concurrent local
  research process was present; the controller checked overlapping cloud tasks.
  Fresh local memory and target `.lake` were absent. Created run memory and
  used the fetched journal for durable continuity. Scope: prove counted body
  traversal with unread input before adapting the binary count-header reader.
- **Preparation:** read the managed Cloud runtime skill and its package/network
  guides, inspected the attached environment, and read saved START instructions.
  The full saved Start gate passed for thesis, Littlewood and Scholz after
  sourcing runtime/shared `env.sh`. Installed all nine exact manifest
  dependencies into this target's own `.lake`; verified URLs, revisions and
  clean tracked sources, matched shared archive pins and reused 2,325 cached
  artifacts without downloads. Scoped imports passed with elan 4.2.4, absolute
  Lean 4.35.0 (`eb6cafb`) and Lake `5.0.0-src+eb6cafb`. Toolchain, manifest and
  Lake options are unchanged. Costly commands use `prepare.py`'s guarded runner
  with two Lean threads, 2 GiB reserve, 12 GiB process-group RSS and a 30-minute
  limit. Requested Astra/xhigh; actual model/settings are not exposed.
- **Checked increment:** added `CountedLiteralBodyMachine.lean` on five Boolean
  stacks. `body_exits` pops one preloaded outer mark and invokes the existing
  literal extractor while retaining the remaining count. `routine_exits`
  loops over that count, consuming exactly the given complete frames while
  preserving arbitrary unread input and output suffixes. `literal_body_exits`
  emits one framed variable per literal, in reverse occurrence order, retaining
  repetitions and both signs of zero. A zero count exits after one test without
  consuming input. Workspace and the outer count finish empty.
  `runSteps_eq` adds exactly one count pop per occurrence to the isolated-loop
  cost; `runSteps_eq_sum` gives the sum of extraction costs plus `2m + 1`.
  `runSteps_le_size_count` bounds execution by `2B + 5m + 1`, and
  `runSteps_le` / `literal_body_exitsLE` give `7B + 1` in consumed body bits
  `B`, independent of either suffix length. `literal_output_length_le` proves
  no output growth separately. These are routine exit contracts with a
  preloaded unary count, not standalone computation from a binary clause
  encoding. Count-header loading, source-order restoration with retained input,
  full formula traversal, malformed-input rejection, full dense renaming and
  new hardness transfer are not claimed.
- **Failed approach/API discovery:** the first target build reduced the cost
  recurrence with associative/commutative `simp` but left `1 + (1 + x) = 2 + x`.
  Restricting simplification to the list/loop equations and closing with
  `omega` fixes the sole failure and removes the unused simp argument warning.
  `extend_exits` retains the independent outer count at unchanged extraction
  cost; `popOne_exits` charges exactly one extra step. The loop invariant uses
  `frames.length - i` marks, the unread `drop i` body plus suffix, and the
  reverse processed `take i` output. It never tests exhaustion of the input.
- **Comparison evidence:** read sibling Coq `SourceAdapter.v` and the per-literal
  `max_clause_variable_time` recurrence in `CompilerComplexity.v` read-only.
  These confirm occurrence-preserving traversal and per-element costs as design
  references; all execution and cost claims above are independently checked
  in Lean. No exact external Coq-library source was needed for this increment.
  Inspected `SatVerify.readLen_exits`: its reader has symbol alphabet `Sym`,
  whereas this adapter uses Boolean stacks. It cannot be composed directly
  without a checked alphabet adaptation. Proving the counted loop first
  isolates that remaining interface instead of assuming it.
- **Files/checks:** added root/audit imports and nine axiom audits; updated
  README, ROADMAP and THEOREM_STATUS, retaining historical notes. The corrected
  targeted build passed 1,323 jobs; full `lake build` passed 2,495 jobs. All nine
  new reports and all 857 nonempty project reports use only `propext`,
  `Classical.choice`, `Quot.sound`; five more are axiom-free. The 155-file
  Lean/config scan finds only the existing explanatory `proof_wanted` comment.
  No new-module warnings; existing warnings elsewhere remain. `git diff --check`
  passes. Commands after sourcing runtime `env.sh`:
  `python3 /tmp/np-run-20261108.py build LeanNPHardness.CountedLiteralBodyMachine`
  and `python3 /tmp/np-run-20261108.py build`. Evidence:
  `/tmp/np-start-20261108.log`, `/tmp/np-readiness-20261108.json`,
  `/tmp/np-counted-body-target-20261108-fixed.log`,
  `/tmp/np-counted-body-full-20261108.log`,
  `/tmp/np-counted-body-audits-20261108.json`, and
  `/tmp/np-counted-body-source-scan-20261108.txt`.
- **Ending state:** the verified increment is ready for an ordinary commit
  and fast-forward push on tracking `main`. A final upstream refresh still
  equalled the starting commit; exact resulting commit and local/tracking/live
  remote equality are recorded in run memory and the final report. No blocker
  remains for this increment. Schedules, sibling sources, shared configuration
  and credentials were unchanged; no Raksasa access or environment publication.
  Remote CI remains separate and unverified.
- **Best next experiment:** implement a Boolean count-header reader on this
  layout, preserving the unread body/suffix and producing unary remaining
  marks. Use the `SatVerify.readLen_exits` Horner decomposition as a template
  with explicit Boolean operations and charged transfers, then compose it
  with `CountedLiteralBody.routine_exits` to consume a complete encoded clause.
  Bound the numeric count by the clause-body size before deriving a polynomial
  in original encoded input bits. Then restore source order with retained
  input, assemble framed `Formula.vars`, and compose with `DictionaryBuild`.
  Do not apply the isolated exhaustion loop to trailing formula input.

## 2026-11-09 22:00 UTC — binary count loading and complete-clause traversal

- **Starting commit:** `7811d053e48a8502de5257f48be7c8ac23456517`.
  Read AGENTS, ROADMAP, THEOREM_STATUS and fetched AUTOMATION_LOG. Verified
  `solresol/lean-np-hardness`, clean generated `work`, sole worktree, ancestry
  and equal live `origin/main`; established tracking `main`, preserving `work`.
  No concurrent local research was present; the controller checked cloud-task
  overlap. Fresh target `.lake` and run memory were absent; created memory and
  used the fetched journal for continuity. Selected the Boolean count-header
  obligation and composed the result with the existing counted body routine.
- **Preparation:** read managed Cloud runtime skill, package/network guides,
  attached-environment status and saved START. Full saved Start gate passed.
  Sourced runtime `env.sh`; restored all nine exact pinned dependencies into
  this target's own `.lake` using independent clones from matching local
  dependency sources, then verified manifest URLs, HEADs and clean tracked
  sources. Reused 2,325 shared archive artifacts with no downloads; scoped
  imports passed. Elan 4.2.4, absolute Lean 4.35.0 (`eb6cafb`) and Lake
  `5.0.0-src+eb6cafb`; committed toolchain, manifest and Lake options unchanged.
  All costly commands use `prepare.py`'s guarded runner: two Lean threads,
  2 GiB reserve, 12 GiB process-group RSS, 30-minute command limit.
  Astra/xhigh was requested; actual model/reasoning settings are not exposed.
- **Checked increment:** `CountHeaderMachine.lean` implements a Boolean
  framed-count reader. `readBits_exits` loads the reversed payload in exactly
  `2b + 2` steps, retaining arbitrary unread input, work and output suffixes.
  `doubleLoop_exits`, `double_exits` and `hornLoop_exits` check the unary
  Horner implementation on the extended Boolean layout. Only the already
  checked arithmetic interpretation (`SatVerify.hornerB`, `hval_encodeNat`)
  is reused from the verifier; its symbol-alphabet machine is not composed.
  `natural_exits` consumes the canonical header for `n`, produces `n` unary
  marks, clears scratch and preserves both suffixes within
  `b * (5n + 8) + 3` steps. The dependence on numeric `n` is explicit.
  `CountedClauseMachine.lean` composes loading and counted extraction.
  `clause_exits` consumes the exact full clause encoding and emits every
  variable frame in reverse occurrence order, preserving both suffixes,
  repetitions and both signs of zero; all count/work stacks finish empty.
  `count_le_body_length` bounds the numeric count by body bits; `runBound_le`
  and `clause_exitsLE` give `N * (5N + 15) + 4` in full original clause bits.
  `output_length_le` separately proves no growth. These are canonical-input
  routine contracts, not standalone packaging or malformed-input rejection.
  Source-order restoration with retained input, full formula traversal, dense
  renaming and new hardness transfer remain separate obligations.
- **Failed attempts/API discoveries:** the first header build required an
  explicit `DecidableEq (Alphabet k)` instance and a typed Boolean list for
  append through the dependent stack alphabet. The doubling equality was
  already reduced to a natural-number equality by `simp`; an extra `congr 1`
  split it incorrectly, whereas direct `omega` closes it. For clause bounds,
  unrestricted `simp` rewrote the encoded length to `listWireSize` before
  exposing the header/body split; `simp only` preserves the required form.
  Normalize the induction hypothesis as well as the target when unfolding
  `encodeNat`, and normalize append lengths in both the output hypothesis
  and goal. Fixed a let-expression layout error and removed unused simp/tactic
  warnings. Final new modules have no warnings; old warnings remain elsewhere.
- **Comparison evidence:** read Coq sibling `SourceAdapter.v` and
  `CompilerComplexity.v` read-only, particularly `clause_length_le_size` and
  the per-literal `max_clause_variable_time` recurrence. They motivate bounding
  the count by the full clause representation and retaining every occurrence.
  Their lambda-calculus costs and proofs are not Lean evidence. No missing
  external Coq source was needed for this increment.
- **Checks/files:** root and Audit imports, ten new axiom reports, README,
  ROADMAP and THEOREM_STATUS synchronized. Targeted build passed 1,454 jobs;
  full `lake build` passed 2,497 jobs. All ten new and all 867 nonempty project
  reports use only `propext`, `Classical.choice`, `Quot.sound`; five further
  reports are axiom-free. The 157-file Lean/config scan finds only the existing
  explanatory `proof_wanted` comment. `git diff --check` passes. Commands after
  sourcing runtime `env.sh`:
  `python3 /tmp/np-run-20261109.py build LeanNPHardness.CountedClauseMachine`
  and `python3 /tmp/np-run-20261109.py build`. Evidence:
  `/tmp/np-start-20261109.log`, `/tmp/np-readiness-20261109.json`,
  `/tmp/np-clause-target-20261109-final.log`, `/tmp/np-clause-full-20261109.log`,
  `/tmp/np-clause-audits-20261109.json`,
  `/tmp/np-clause-source-scan-20261109.txt`.
- **Ending state:** verified increment ready for ordinary commit and push on
  tracking `main`; exact resulting commit and local/tracking/live remote
  equality are recorded in run memory and the final report. No blocker remains
  for this increment. No sibling source edits, schedule changes, Raksasa
  access or environment publication. Remote CI remains separate and unverified.
- **Best next experiment:** restore source order while retaining unread input
  and an arbitrary output suffix. Keep the extracted clause body isolated in
  a dedicated buffer and adapt the checked `FrameReverse` routine to that
  buffer/output layout with a proved stack embedding or reindexing. Do not
  use `moveAll` across the caller's output suffix or run the isolated reversal
  loop on trailing formula input. Then add an independent outer formula count,
  assemble framed `Formula.vars` and compose with `DictionaryBuild`.

## 2026-11-11 22:15 UTC — ordered clause variables with retained caller suffixes

- **Start and scope:** `37272c30c625f695c1c5fdfb6d92a180a109e5ff`.
  Read AGENTS, current ROADMAP/status and fetched journal continuity. Verified
  `solresol/lean-np-hardness`, clean generated `work`, sole worktree, ancestry
  and equal live `origin/main`; established tracking `main`, preserving `work`.
  No local concurrent research process was present. Prior run memory and target
  dependencies were absent; created memory. Selected source-order restoration
  for one complete encoded clause with arbitrary input and output suffixes.
- **Scoped preparation:** read managed Cloud runtime skill, its package/network
  guides and saved START. This run explicitly authorized scoped target checks
  and installation of exact target dependencies, superseding START's older
  all-project gate. The missing sibling Scholz receipt was not repaired or
  fabricated. Sourced runtime `env.sh`; verified the shared helper deployment,
  unchanged toolchain/manifest/Lake hashes, elan 4.2.4, absolute Lean 4.35.0 and
  Lake binaries, all nine exact manifest revisions/URLs and clean tracked
  dependency sources. Installed missing sources only into target `.lake`;
  matched shared archive pins and reused 2,325 artifacts without downloads.
  Scoped imports passed. All Lean commands use `prepare.py`'s guarded runner:
  two threads, 2 GiB disk reserve, 12 GiB process-group RSS, 30-minute limit.
  Requested GPT-6 Astra/xhigh; actual model/reasoning identifier is not exposed.
- **Checked declarations:** new `OrderedClauseMachine.lean`, namespace
  `MachinePrimitives.OrderedClause`. Added the six-stack layout (`Stack`,
  `Alphabet`, `ExtraAlphabet`, finite alphabet instance, `contents`), relocation
  definitions `reverseStack`, `reverseBits`, `reverseStacks`, `reverseStmt`,
  `reverseCfg`, `reverseRoutine`, and composed `routine` / `runBound`.
  Theorems `reverseStacks_update`, `reverseStmt_stepAux`, `reverse_step`,
  `reverse_run`, `reverseRoutine_exits` check exact simulation while retaining
  arbitrary caller input and remaining-count contents. `restore_exits` runs
  frame reversal only on the isolated buffer. `clause_exits` emits every framed
  variable in source order, retaining repetitions, both signs of zero and both
  suffixes, with all workspace empty. `runBound_eq` charges the previous clause
  bound plus exact reversal overhead `2V + 3m + 1`; `runBound_le` and
  `clause_exitsLE` give `N * (5N + 20) + 5` in original full clause bits.
  `output_length_le` proves no growth separately. Canonical-input routine
  contracts only: no formula traversal, standalone function packaging,
  malformed-input rejection, full dense renaming or new hardness transfer.
- **Failed approach/discovery:** initial push/pop simulation attempted to
  rewrite a destination update whose dependent alphabet hid the matching stack
  projection. Rewriting the induction hypothesis first and then specializing
  the source stack closes the simulation without changing options. `simp`
  cannot refold `BinaryNatLists.encodeNat` with a reverse modifier; unfold it
  and normalize `List.map_map` for the length equality. Removed unused simp
  arguments. No timeout occurred. The isolated buffer avoids both whole-body
  transfer cost and any scan of caller suffixes; reversal costs `2V + 3m + 1`.
- **Coq comparison:** read sibling `SourceAdapter.v` and `CompilerComplexity.v`
  read-only. Missing list-library source was retrieved separately under
  `/tmp/np-coq-comparison-20261111`, made read-only, pinned to Undecidability
  `1.0.1+8.16`, with opam/archive SHA-256
  `96febb4482b41810782dca089144b1bffcb91ab1975dc9e312efacf3bf2e4371`.
  `termT_rev_append`, `termT_rev`, `rev_concat_rev`, `size_rev` are design
  comparisons only; their Coq terms and lambda-calculus costs are not Lean evidence.
- **Checks and evidence:** targeted build passed 1,456 jobs; final `lake build`
  passed 2,498 jobs with no new-module warnings. All 11 new and all 878 nonempty
  project axiom reports use only `propext`, `Classical.choice`, `Quot.sound`;
  five further reports are axiom-free. The 158-file Lean/config token scan
  finds only the existing explanatory `proof_wanted` comment. `git diff --check`
  passes. Root/Audit imports and README/ROADMAP/status synchronized.
  Commands after sourcing runtime `env.sh`: `python3 /tmp/np-run-20261111.py prepare`,
  `python3 /tmp/np-run-20261111.py build LeanNPHardness.OrderedClauseMachine`,
  `python3 /tmp/np-run-20261111.py build`. Evidence in `/tmp/np-readiness-20261111.json`,
  `/tmp/np-ordered-clause-target-20261111-v2.log`,
  `/tmp/np-ordered-clause-full-20261111.log`,
  `/tmp/np-ordered-clause-audits-20261111.json`, and
  `/tmp/np-ordered-clause-source-scan-20261111.json`.
- **Ending state:** verified increment ready for ordinary commit and push;
  upstream refresh still equals the starting commit. Exact commit and final
  local/tracking/live-remote equality are recorded in run memory and the final
  report. No blocker remains for this increment. No sibling changes, Raksasa
  access, schedule changes or environment publication; remote CI is unverified.
- **Next target:** add an independent outer formula count and prove traversal
  of exactly its clauses with retained trailing input. Accumulate all variable
  frames in reverse global order, then use the isolated-buffer restoration once;
  merely prepending ordered clause bodies reverses clause groups. Prove the
  resulting body equals framed `Formula.vars`, then handle its total count header
  and compose with `DictionaryBuild`, charging every phase in original formula bits.

## 2026-11-12 22:17 UTC — counted formulas with a global variable-order invariant

- **Start/scope:** `b854b222155868f899073c923f29bca458c9733e`. Read saved
  START, managed Cloud runtime/package/network instructions, AGENTS, ROADMAP,
  status and fetched journal continuity. Verified `solresol/lean-np-hardness`,
  clean generated `work`, sole worktree and live `origin/main` equality;
  established tracking `main` after ancestry checks and preserved `work`.
  No other local research/Lean process was present. The other remote branch
  has two divergent README/licence commits dated 2026-10-15 and was preserved;
  cross-thread task status is not exposed here. The final upstream refresh
  still equals the starting commit. Prior target `.lake` and run memory were
  absent; created memory and used this fetched journal as durable continuity.
- **Preparation:** scoped target preparation was explicitly authorized; no
  sibling build workspace was repaired or changed. Sourced runtime `env.sh`,
  verified the shared helper deployment and unchanged toolchain/manifest/Lake
  hashes, elan 4.2.4, absolute Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)
  and Lake `5.0.0-src+eb6cafb`. Restored nine exact manifest Git revisions from
  their recorded URLs into this target's own `.lake`, verified clean tracked
  dependency sources, and reused 2,325 shared archives with no cache downloads.
  Scoped imports passed. All costly commands used `prepare.py`'s guarded
  runner: two Lean threads, 2 GiB reserve, 12 GiB process-group RSS and a
  30-minute limit. GPT-6 Astra/xhigh was requested; actual model/reasoning
  settings are not exposed, so selection is unverified.
- **Checked contribution:** `CountedFormulaMachine.lean` adds a six-stack
  executable routine. `body_exits` pops one independent outer mark and consumes
  a whole clause; `traversal_exits` proves the global reverse of `Formula.vars`,
  retaining all occurrences and both arbitrary caller suffixes. Empty clauses
  consume a mark but emit no frames. `count_le_body_length` handles their
  nonempty count headers. `traversalBound_le` gives `B * (5B + 21) + 1`, charging
  every outer pop/test. `moveCount_exits` isolates the decoded outer marks in
  exactly `2m + 1` steps. `encode_eq`, `formula_exits`, `runBound_le` and
  `formula_exitsLE` include binary header loading, count transfer and traversal
  within `N * (10N + 31) + 5` in complete original formula bits. All counters
  and scratch finish empty. `output_length_le` and `formula_output_length_le`
  independently prove no output growth. This is a canonical-input routine
  contract returning a globally reversed variable body, not yet framed
  source-order `Formula.vars` or a standalone polynomial encoding conversion.
- **Failures/API discoveries:** the first build needed explicit unfolding of
  routine/stack wrappers and normalization of `1 + C + 1` to `C + 2` for the
  loop bound. For count transfer, an untyped identity map hid the destination
  dependent alphabet; typing it fixed elaboration, but rewriting a manually
  reconstructed nested update still did not match. Converting directly from
  `moveAll_exits`, closing routine equality explicitly and proving stack
  equality pointwise resolved this. `simp` left a bare `clauseBits` function
  in the encoding identity; `rfl` closes it after structural normalization.
  Normalize append lengths in both hypotheses and goal for the size bound.
  Removed unused simp arguments. No timeout or resource-limit failure occurred.
- **Comparison:** read Coq `SourceAdapter.v` and `CompilerComplexity.v` only,
  especially `max_cnf_variable_time`, `formula_length_le_size` and
  `clause_size_le_formula_size`. Their nested traversal/cost decomposition
  motivated the Lean proof; their lambda-calculus costs and Coq terms are not
  Lean evidence. No missing external Coq source was required for this increment.
- **Verification/files:** targeted build passed 1,455 jobs; full `lake build`
  passed 2,499 jobs. The new module has no warnings. All twelve new and all 890
  nonempty project axiom reports use only `propext`, `Classical.choice`,
  `Quot.sound`; five more reports are axiom-free. The 159-file Lean/config scan
  found only the existing explanatory `proof_wanted` comment. `git diff --check`
  passed. Root/Audit imports and README/ROADMAP/status synchronized. Commands
  after sourcing runtime `env.sh`: `python3 /tmp/np-run-20261112.py prepare`,
  `python3 /tmp/np-run-20261112.py build LeanNPHardness.CountedFormulaMachine`,
  and `python3 /tmp/np-run-20261112.py build`. Evidence:
  `/tmp/np-readiness-20261112.json`, `/tmp/np-formula-target-20261112-v5.log`,
  `/tmp/np-formula-full-20261112.log`, `/tmp/np-formula-audits-20261112.json`,
  `/tmp/np-formula-source-scan-20261112.json`.
- **Ending state:** checked increment ready for ordinary commit and push on
  tracking `main`; exact resulting commit and HEAD/tracking/live-remote equality
  are recorded in run memory and the final report after push. No blocker remains
  for this increment. No sibling source/build changes, Raksasa access, schedule
  changes or environment publication. Remote CI is unverified.
- **Next experiment:** extend this routine with an isolated buffer and separate
  caller-output stack, then restore all complete frames once to obtain global
  source-order `Formula.vars` while retaining trailing input and output. Charge
  the embedding/restoration cost, then generate its total occurrence-count
  header for `FramedNatList` assembly and compose with `DictionaryBuild`.
  Do not prepend individually ordered clause bodies or scan caller suffixes.

## 2026-11-13 22:05 UTC — global source-order formula variables with retained suffixes

- **Start/scope:** `5b1783a3d9e1badc4604a4e644b678fac027ee90` for the authorized
  22:00 UTC run (14 November in Sydney). Read saved START, managed Cloud
  runtime/package/network instructions, AGENTS, current roadmap/status and
  fetched journal continuity, including prior relocation failures. Verified
  `solresol/lean-np-hardness`, clean generated `work`, sole worktree and live
  `origin/main` equality; preserved `work` and established tracking `main`
  after ancestry checks. No local concurrent research process was present;
  parent reported no overlapping worker. Prior run memory was absent in this
  snapshot, so created it. Final upstream refresh still equals the starting
  commit. Requested GPT-6 Astra/xhigh; exposed identity is Codex based on GPT-6,
  with precise variant and reasoning effort not exposed or verifiable.
- **Scoped preparation:** explicitly authorized target-only readiness and
  exact dependency installation supersede START's older all-project gate.
  Sourced runtime `env.sh`; verified shared helper deployment, unchanged
  toolchain/manifest/Lake-option hashes, elan 4.2.4, absolute Lean 4.35.0
  (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Lake 5.0.0-src+eb6cafb.
  Installed all nine missing exact manifest revisions/URLs only into this
  target's `.lake`, then verified clean tracked dependency sources. Shared
  archive pins matched exactly: reused 2,325 archives without downloads.
  Scoped imports passed. All costly commands used `prepare.py`'s guarded
  runner with two Lean threads, 2 GiB reserve, 12 GiB process-group RSS and
  a 30-minute limit. No pin changes, `lake update` or sibling preparation.
- **Checked contribution:** new `OrderedFormulaMachine.lean`, namespace
  `MachinePrimitives.OrderedFormula`. Seven-stack layout and finite alphabets;
  `reverseStack`, `reverseBits`, `reverseStacks`, `reverseStmt`, `reverseCfg`
  and `reverseRoutine` relocate complete-frame reversal to isolated buffer
  and caller output. `reverseStacks_update`, `reverseStmt_stepAux`,
  `reverse_step`, `reverse_run` and `reverseRoutine_exits` check exact
  simulation, retaining caller input and both independent counters.
  `restore_exits` preserves arbitrary contents of those three stacks.
  `formula_exits` composes full formula extraction with restoration, emitting
  exactly `formula.vars.flatMap BinaryNatLists.encodeNat` above caller output,
  retaining all occurrences and both suffixes, with empty workspace.
  `runBound_eq` charges exactly `2V + 3m + 1` restoration steps;
  `vars_length_le`, `runBound_le` and `formula_exitsLE` give
  `N * (10N + 36) + 6` in original complete formula bits. `output_length_le`
  proves no growth separately. Empty clauses and both signs of zero are
  covered. Canonical-input routine contracts only: no total occurrence-count
  header, standalone encoding conversion, malformed-input rejection, full
  dense-renaming runtime or new hardness transfer.
- **Failures/API discoveries:** no failed Lean build, timeout or resource
  failure. Reused the earlier successful update-before-stack-cases simulation
  pattern instead of the recorded failed dependent-update rewrite. Existing
  `CNF.Formula.vars_length_le_encodedSize` plus `encode_length` supplies the
  occurrence bound without another induction. `List.length_flatMap`,
  `map_reverse` and `sum_reverse` transfer the output-size bound without
  changing any frame or bit order. The new module builds without warnings.
- **Coq comparison:** read sibling `SourceAdapter.v` and
  `CompilerComplexity.v` only, including occurrence-preserving syntax,
  `formula_length_le_size`, `clause_size_le_formula_size` and nested
  `max_cnf_variable_time`. Their decomposition is a design comparison;
  neither Coq proofs nor lambda-calculus costs count as Lean evidence. No
  missing external Coq library source was needed for this increment.
- **Verification/files:** root/Audit imports, twelve new axiom reports,
  README, ROADMAP and THEOREM_STATUS synchronized. Targeted build passed
  1,457 jobs; full `lake build` passed 2,500 jobs. All twelve new and all
  902 nonempty project audits use only `propext`, `Classical.choice`,
  `Quot.sound`; five more are axiom-free. The 160-file Lean/config scan finds
  only the existing explanatory `proof_wanted` comment. Complete diff reviewed
  and `git diff --check` passed. Commands after sourcing runtime `env.sh`:
  `python3 /tmp/np-run-20261113.py prepare`,
  `python3 /tmp/np-run-20261113.py build LeanNPHardness.OrderedFormulaMachine`,
  and `python3 /tmp/np-run-20261113.py build`. Evidence:
  `/tmp/np-prepare-20261113.log`, `/tmp/np-readiness-20261113.json`,
  `/tmp/np-ordered-formula-target-20261113-v1.log`,
  `/tmp/np-ordered-formula-full-20261113.log`,
  `/tmp/np-ordered-formula-audits-20261113.json`,
  `/tmp/np-ordered-formula-source-scan-20261113.json`.
- **Ending state:** checked increment ready for ordinary commit/push on
  tracking `main`; the resulting full hash and local/tracking/live-remote
  equality are recorded after push in run memory and the final report.
  No blocker remains for this increment. No sibling edits, Raksasa access,
  schedule changes or environment publication. Remote CI is unverified.
- **Next experiment:** compute and prepend the total occurrence-count header,
  obtaining `FramedNatList`-encoded `Formula.vars`, then compose with
  `DictionaryBuild`. Count only the isolated body; preserve both caller
  suffixes and charge header generation/assembly to original formula bits.
  Inspect `FramedSucc` and `FramedListCons.count_exits` for a checked header
  update kernel, accounting for every transfer rather than treating pure
  `vars.length` as an executable operation.

## 2026-11-14 22:00 UTC — executable framed occurrence-count kernel

- **Start/scope:** `b6ec487cc7aba01c3c1b1cb8fdbda3be99b93d8d` for the
  authorized daily invocation (15 November in Sydney). Read managed Cloud
  runtime/package/network guidance, saved START, AGENTS, current roadmap/status
  and fetched journal, including prior successor and stack-update lessons.
  Verified `solresol/lean-np-hardness`, clean generated `work`, sole worktree
  and live `origin/main` equality. Preserved `work` and established tracking
  `main` after clean-state/ancestry checks. No concurrent local researcher was
  present; parent confirmed no overlapping worker. Published snapshot lacked
  prior run memory, so created it and used the fetched journal for continuity.
  Exposed identity is Codex based on GPT-6; precise model variant and reasoning
  effort are unavailable. Requested Astra/xhigh cannot be verified.
- **Scoped readiness:** explicit authorization permits target-only exact
  dependency installation despite START's older all-project gate. Sourced
  runtime `env.sh`, verified deployed helpers and unchanged toolchain,
  manifest and Lake-option hashes, elan 4.2.4, absolute Lean 4.35.0
  (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Lake 5.0.0-src+eb6cafb.
  Installed nine missing exact manifest URL/revision pairs into this target's
  own `.lake`; dependency sources are clean. Shared archive pins match:
  reused 2,325 cached archives with no downloads; scoped imports passed.
  Costly commands use `prepare.py`'s guarded runner with two Lean threads,
  2 GiB disk reserve, 12 GiB process-group RSS and a 30-minute command limit.
  No pin changes, `lake update`, sibling preparation or environment publication.
- **Checked contribution:** new `UnaryCountMachine.lean` supplies a six-stack
  finite Boolean TM2. `increment_exits` consumes one mark, runs framed
  successor, and restores the counter through two exactly charged transfers.
  `countLoop_exits` counts arbitrary Boolean marks, ignoring their values,
  with every loop test charged. `emit_exits` prepends the full header without
  inspecting caller output. `routine_exits` initializes zero explicitly,
  emits `BinaryNatLists.encodeNat marks.length`, preserves the arbitrary
  output suffix and clears every work stack. `natural_exits` specializes to
  replicated unary marks. `header_length_le` bounds output by `2m + 1`;
  `runSteps_le`, `routine_exitsLE` and `outputsInTime` give
  `m * (12m + 30) + 8`, including initialization, all transfers, cleanup,
  reset and halt. `computableInPolyTime` packages `List.length` from
  `RawBoolList.finEncoding` to `FramedNat.finEncoding`. The input size is the
  supplied mark count, not an already encoded count's bit length. This is
  the executable header-generation kernel; extracting occurrence marks from
  a formula, full framed variable-list assembly and dense renaming remain
  separate. No new hardness transfer is claimed.
- **Failures/API discoveries:** first targeted build rejected mandatory
  `simp only` on transfer goals already in normal form and an unavailable
  `nlinarith` tactic. Optional wrapper unfolding handles those transfer goals;
  distributing `Nat.mul_add` lets existing `omega` close the polynomial bound
  without another tactic import. Removing a redundant `rfl` branch for linter
  cleanup initially also removed needed pointwise update proofs; explicit
  sequential `stack_eq` restores those proofs without warnings. Third target
  build passes. Existing `FramedSucc.frame_length_le` plus induction bounds
  the counter size including zero and carry overflow, without introducing a
  raw-numeric cost assumption. No resource guard fired.
- **Coq comparison:** read sibling `SourceAdapter.v` and
  `CompilerComplexity.v` only, including occurrence-preserving source syntax,
  `formula_length_le_size`, `clause_length_le_size`, and the explicit
  `max_cnf_variable_time` / `cnf_has_variables_time` recurrences. These
  motivate charging traversal and size separately. Coq lambda-calculus
  costs and proof terms are not Lean evidence; no external Coq source was
  needed for this small kernel.
- **Verification:** targeted build passed 1,286 jobs; full `lake build`
  passed 2,501 jobs. Root/Audit imports updated; eleven new axiom reports
  added. All eleven new and all 913 nonempty project axiom reports use only
  `propext`, `Classical.choice`, `Quot.sound`; five reports are
  axiom-free. The 161-file Lean/config scan finds only the existing
  explanatory `proof_wanted` comment. New module has no warnings. Complete diff
  reviewed and `git diff --check` passed. Commands after sourcing runtime
  `env.sh`: `python3 /tmp/np-run-20261114.py prepare`,
  `python3 /tmp/np-run-20261114.py build LeanNPHardness.UnaryCountMachine`,
  and `python3 /tmp/np-run-20261114.py build`. Evidence:
  `/tmp/np-readiness-20261114.json`, `/tmp/np-prepare-20261114.log`,
  `/tmp/np-unary-count-target-20261114-v3.log`,
  `/tmp/np-unary-count-full-20261114.log`,
  `/tmp/np-unary-count-audits-20261114.json`,
  `/tmp/np-unary-count-source-scan-20261114.json`.
- **Ending state:** verified increment prepared for ordinary commit/push on
  tracking `main`; full resulting hash and HEAD/tracking/live-remote equality
  are recorded after push in run memory and the final report. Final fetch
  still matched the starting commit (0 ahead / 0 behind), with no concurrent
  local researcher. No remaining blocker for this increment. Sibling
  repositories remain untouched; no Raksasa access, schedule changes or
  environment publication. Remote CI is unverified.
- **Next experiment:** extend isolated complete-frame restoration with one
  unary mark per frame. Prove source-order output and exactly
  `List.replicate formula.vars.length true` on an independent mark stack,
  retaining caller input. Then embed `UnaryCount.routine` to prepend its
  header above the restored body and caller output without scanning either.
  Charge mark generation, embedding and header assembly using
  `OrderedFormula.vars_length_le`; compose the resulting full `FramedNatList`
  encoding with `DictionaryBuild` only after the complete contract builds.

## 2026-11-15 22:13 UTC (16 November Sydney) — source-order formula variables with occurrence marks

- **Start/scope:** `f5c720a924cb91cc8600711e6959f0f1dd631619`, authorized
  daily run for 16 November Sydney. Read AGENTS, roadmap/status, fetched
  journal, managed Cloud runtime guidance and saved START. Verified
  `solresol/lean-np-hardness`, clean generated `work`, sole worktree and live
  `origin/main` equality; preserved `work` and established tracking `main`
  after clean-state/ancestry checks. No concurrent local researcher was
  present; the parent reports the preceding run completed and synchronized.
  Snapshot lacked prior memory, so created it and used this journal for
  continuity. Requested GPT-6 Astra/xhigh; exposed identity is Codex based
  on GPT-6, with variant/effort and a model-switch control unavailable.
- **Readiness:** explicit target-only preparation authorization supersedes
  START's older all-project gate. Sourced runtime `env.sh`; verified deployed
  helpers and unchanged toolchain/manifest/Lake-option hashes, elan 4.2.4,
  absolute Lean 4.35.0 (`eb6cafb`) and its exact Lake binary. Installed nine
  missing exact manifest URL/revision pairs only into this target's `.lake`.
  Dependency HEADs and clean tracked sources passed before and after builds.
  Shared-cache toolchain/common pins match; reused 2,325 archives without
  downloads, and scoped imports passed. Costly commands use `prepare.py`'s
  guarded runner: two Lean threads, 2 GiB reserve, 12 GiB process-group RSS,
  30-minute limit. No pin changes, `lake update`, sibling preparation or
  environment publication. An overlapping read-only readiness invocation
  correctly refused the build lock; the final post-build check passed.
- **Checked contribution:** `MarkedFormulaMachine.lean` supplies an eight-stack
  finite Boolean routine. `moveFrame_exits` lifts the existing isolated
  frame mover and charges one separate mark push, costing `2L + 3` per frame.
  `restore_exits` preserves caller input, both independent counters, output
  and prior marks while reversing complete frame order and adding exactly
  one `true` per frame. `restoreSteps_eq` gives exact cost `2V + 4m + 1`,
  including every loop test. `formula_exits` composes complete-formula
  extraction with marked restoration, producing the source-order body of
  `Formula.vars` and `List.replicate formula.vars.length true`; all other
  workspace clears. Empty clauses, both signs of zero and repeated variables
  are retained. `output_lengths_le` separately bounds body and marks by
  original formula bits `N`; `runBound_eq`, `runBound_le` and
  `formula_exitsLE` give `N * (10N + 37) + 6`, independent of caller suffixes.
  Header assembly, standalone formula conversion, malformed-input rejection,
  full dense renaming and new hardness transfer are not claimed.
- **Failures/API discovery:** first target build passed with one unreachable
  `omega` fallback. Replacing the entire conversion with direct `exact
  seq_exits ...` failed in the first full build: expected-type inference
  selected the wrong intermediate step count before reading the component
  proofs. Retaining `convert ... using 1` and discharging its equalities with
  `rfl` removes the fallback and passes without warnings. This is a useful
  distinction between arithmetic equality and expected-type inference; no
  new arithmetic lemma or larger proof-search limit was needed. No resource
  guard fired. Existing checked stack relocation plus `extend_exits` avoided
  duplicating the earlier dependent-update simulation.
- **Coq comparison:** read sibling `SourceAdapter.v` and
  `CompilerComplexity.v`, including occurrence-preserving list syntax,
  `formula_length_le_size`, `clause_length_le_size` and explicit traversal
  recurrences. The exact complexity-library source was absent; checked out
  pinned `14b5f413d2fb7adecde79c5451b483f9a1af59a8` separately at
  `/tmp/np-coq-complexity-20261115`, verified clean and made it read-only.
  `theories/NP/SAT/SAT.v` retains clause/formula lists and uses occurrence
  lengths in `size_clause` / `size_cnf`; it does not supply Lean evidence.
  No Coq proof term or lambda-calculus runtime was imported as a Lean result.
- **Verification/files:** root and Audit imports, eight headline axiom reports,
  README, ROADMAP and THEOREM_STATUS updated. Targeted build passed 1,458
  jobs; final full `lake build` passed 2,502 jobs with no new-module warnings.
  All eight new and all 921 nonempty project audits use only `propext`,
  `Classical.choice`, `Quot.sound`; five further reports are axiom-free.
  The 162-file Lean/config scan finds only the existing explanatory
  `proof_wanted` comment. Diff review and `git diff --check` passed.
  Commands after sourcing runtime `env.sh`:
  `python3 /tmp/np-run-20261115.py prepare`,
  `python3 /tmp/np-run-20261115.py build LeanNPHardness.MarkedFormulaMachine`,
  `python3 /tmp/np-run-20261115.py build`, and final `check`.
  Evidence: `/tmp/np-readiness-20261115.json`,
  `/tmp/np-marked-formula-target-v1.log`,
  `/tmp/np-marked-formula-full-v1-20261115.log` (failed cleanup),
  `/tmp/np-marked-formula-full-20261115.log` (passed),
  `/tmp/np-marked-formula-audits-20261115.json`, and
  `/tmp/np-marked-formula-source-scan-20261115.json`.
- **Ending state:** verified increment ready for ordinary commit/push on
  tracking `main`; exact commit and local/tracking/live-remote equality are
  recorded after push in run memory and the final report. No blocker remains
  for this increment. No sibling edits, Raksasa access, schedule changes or
  environment publication. Remote CI remains unverified.
- **Next experiment:** embed `UnaryCount.routine` into the eight-stack layout
  after `MarkedFormula.routine`, using the now-empty buffer/count/work and
  one emptied counter for its four private stacks. Preserve caller input;
  route the mark stack and caller output directly. Prepend the generated
  header above the restored body without scanning the output suffix, prove
  full `BinaryNatLists.encodeNatList formula.vars`, and bound the sum of both
  phases using `OrderedFormula.vars_length_le`. Only then package the
  standalone `FramedNatList` conversion and compose with `DictionaryBuild`.

## 2026-11-16 22:11 UTC (17 November Sydney) — complete framed formula-variable conversion

- **Start/scope:** `b8afbf3032bcf4877e1480f3b75797bf8242d356`, authorized
  daily run for 17 November Sydney. Read AGENTS, current roadmap/status,
  fetched journal, managed Cloud runtime guidance and saved START. Verified
  `solresol/lean-np-hardness`, clean generated `work`, sole worktree and live
  `origin/main` equality. Preserved `work`; established tracking `main` only
  after clean-state and ancestry checks. Controller checked task overlap;
  no concurrent local researcher was present and no new worker was launched.
  Snapshot lacked prior memory, so created it and used this journal for
  continuity. Requested Astra/xhigh cannot be verified: exposed identity is
  Codex based on GPT-6 and no model-switch control is available.
- **Readiness:** target-only dependency preparation is explicitly authorized,
  superseding START's older all-project gate. Sourced runtime `env.sh`,
  verified deployed helpers and unchanged toolchain/manifest/Lake-option
  hashes, elan 4.2.4, absolute Lean 4.35.0 (`eb6cafb`) and exact Lake binary.
  Installed nine missing exact manifest URL/revision pairs only into this
  target's `.lake`. Dependency HEADs and clean tracked sources passed before
  and after builds. Shared-cache toolchain/common pins match; reused 2,325
  archives without downloads, and scoped imports passed. Costly commands
  use `prepare.py`'s guarded runner: two Lean threads, 2 GiB disk reserve,
  12 GiB process-group RSS and a 30-minute limit. No pin changes, `lake update`,
  sibling preparation or environment publication.
- **Checked contribution:** new `FormulaVariablesMachine.lean` composes
  marked extraction and binary header generation on the same eight Boolean
  stacks. `headerStacks_update`, `headerStmt_stepAux`, `header_step`,
  `header_run` and `headerRoutine_exits` relocate the six-stack count routine
  with unchanged exact cost. `header_exits` reuses emptied buffer/count/work/
  inner stacks, preserves arbitrary caller input and unused outer-counter
  contents, and prepends the count without scanning caller output.
  `formula_exits` produces exactly `BinaryNatLists.encodeNatList formula.vars`
  in source order with every occurrence, both suffixes and empty workspace.
  Empty clauses, repetitions and both signs of zero are covered.
  `runBound_le` / `formula_exitsLE` charge both phases by
  `N * (22N + 67) + 14` in original formula bits, independent of suffixes.
  `output_length_le` separately gives `3N + 1` bits. `outputsInTime` includes
  canonical reset and halt; `computableInPolyTime` computes `Formula.vars`
  from `CNF.Formula.finEncoding` to `FramedNatList.finEncoding`.
  Dictionary composition, malformed-input rejection, full dense renaming
  and new hardness transfer are not claimed.
- **Failures/API discovery:** first targeted build failed only at the final
  `outputsInTime` rewrite: after applying `toMachine_outputsInTime_le`, the
  goal displayed expanded `toMachine`, while stack equalities named
  `computer`; implicit transparency prevented `rw` from matching. Explicitly
  changing the goal back to `routine.ExitsLE (initList computer _).stk _
  (haltList computer _).stk` fixes the wrapper without changing the machine
  or increasing proof-search limits. Second targeted build passes without
  new-module warnings. Update-before-stack-cases simulation handles the
  dependent stack family; `Nat.mul_le_mul` transports the count polynomial
  using the existing `OrderedFormula.vars_length_le`. No resource guard fired.
- **Coq comparison:** read sibling `SourceAdapter.v` and
  `CompilerComplexity.v` only, including occurrence-preserving syntax,
  formula/clause length bounds and explicit traversal recurrences. Missing
  complexity-library source was fetched at exact pin
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8` into the separate, clean, read-only
  `/tmp/np-coq-complexity-20261117`. Its `theories/NP/SAT/SAT.v` retains
  clause/formula lists and counts occurrences in `size_clause` / `size_cnf`.
  No Coq proof or lambda-calculus cost is used as Lean evidence.
- **Verification/files:** root/Audit imports, twelve new axiom reports,
  README, ROADMAP, THEOREM_STATUS and predecessor-module documentation
  synchronized. Targeted build passed 1,461 jobs; full build and final
  incremental full build after documentation comments passed 2,503 jobs.
  The four basic embedding audits use only `propext`, `Quot.sound`; the
  other eight add `Classical.choice`. All 933 nonempty project reports use
  only those standard axioms; five more are axiom-free. The 163-file
  Lean/config scan finds only the existing explanatory `proof_wanted` comment.
  Diff review and `git diff --check` passed. Commands after sourcing runtime
  `env.sh`: `python3 /tmp/np-run-20261117.py prepare`,
  `python3 /tmp/np-run-20261117.py build LeanNPHardness.FormulaVariablesMachine`,
  `python3 /tmp/np-run-20261117.py build`, and final `check`.
  Evidence: `/tmp/np-readiness-20261117.json`,
  `/tmp/np-prepare-20261117.log`, `/tmp/np-formula-variables-target-v1.log`
  (failed wrapper), `/tmp/np-formula-variables-target-v2.log` (passed),
  `/tmp/np-formula-variables-full-20261117.log`,
  `/tmp/np-formula-variables-final-20261117.log`,
  `/tmp/np-formula-variables-audits-20261117.json`, and
  `/tmp/np-formula-variables-source-scan-20261117.json`.
- **Ending state:** verified increment prepared for ordinary commit/push on
  tracking `main`; full resulting hash and local/tracking/live-remote equality
  are recorded after push in run memory and the final report. No blocker for
  this increment. Siblings untouched; no Raksasa access or schedule changes.
  Parent handles the separate post-push synchronization. Remote CI unverified.
- **Next experiment:** compose `FormulaVariables.computableInPolyTime` with
  `MachineAdapters.DictionaryBuild.computableInPolyTime`; use
  `DictionaryConstruction.build_vars` to identify `Formula.variableDictionary`.
  Then use `MachineAdapters.retainInputComputableInPolyTime` to return the
  dictionary alongside the original formula, charging all copying and
  intermediate sizes through checked composition. This prepares repeated
  dense-index lookup without dropping or reordering source occurrences.


## 2026-11-17 22:07 UTC — polynomial-time formula dictionary with retained source

- **Start/scope:** `d38f56afc7a50b8a6381ff16f481ce219b408904`, clean generated
  `work`. Read AGENTS, roadmap/status, fetched journal, saved START and managed
  Cloud runtime guidance. Verified `solresol/lean-np-hardness`, sole worktree,
  clean state, ancestry and equality with fetched/live `origin/main` before
  establishing tracking `main`; preserved `work` at the starting commit.
  Parent checked run overlap; no concurrent local Lean researcher was present.
  Snapshot lacked run memory, so created it and used this journal for continuity.
  Requested Astra/xhigh is not verifiable from this runtime: exposed identity
  is Codex based on GPT-6, with no exposed model/effort confirmation.
- **Readiness:** sourced `/workspace/shared/theorem-provers/runtime/env.sh`;
  verified the deployed guarded runner, elan 4.2.4, absolute Lean 4.35.0
  (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Lake 5.0.0-src+eb6cafb.
  Toolchain/manifest/Lake-option hashes match the starting commit and remain
  unchanged. Installed nine missing exact URL/revision pairs only in this
  target's `.lake`, under the explicit scoped-setup authorization. All HEADs,
  origin URLs and clean tracked dependency sources verified before/after builds.
  Common shared-cache toolchain and dependency pins match; reused 2,325 cached
  archives with no downloads; all nine direct Mathlib imports passed.
  Commands use `prepare.py`'s guarded runner with two Lean threads, 2 GiB disk
  reserve, 12 GiB process-group RSS and a 30-minute command limit. No guard
  fired; no pin changes, `lake update`, sibling preparation or publication.
- **Checked increment:** new `FormulaDictionaryMachine.lean`.
  `FormulaDictionary.computableInPolyTime` composes the complete framed
  `Formula.vars` extractor with `DictionaryBuild.computableInPolyTime`;
  `DictionaryConstruction.build_vars` identifies the output with the exact
  `Formula.variableDictionary`. Executable `prepare` returns that dictionary
  and the unchanged source, under `outputEncoding`, the tagged framed-list /
  binary-CNF pair. `prepare_formula`, `prepare_dictionary_nodup` and
  `lookup_prepare` preserve source occurrences, confine deduplication to the
  auxiliary dictionary, and identify lookup with `denseIndex`, respectively.
  `prepare_encode_length_le` separately bounds output by `4N + 1` tagged
  symbols for original formula bit length `N`. `preservingComputableInPolyTime`
  uses checked input duplication and pair-left computation, with all copying,
  intermediate transfers, cleanup and halting charged by the checked generic
  TM2 composition polynomial in original input bits. No repeated-lookup loop,
  full dense renaming, malformed-stream rejection or new hardness transfer
  is claimed.
- **Failures/API discovery:** no failed Lean build or new-module warning.
  `simpa only [Function.comp_def, DictionaryConstruction.build_vars]` transports
  the composed witness directly to the existing dictionary function.
  The exact retention helper is
  `MachineAdapters.PairDuplication.retainInputComputableInPolyTime`.
  `PairEncoding.finEncoding_encode_length` and the existing dictionary-size
  theorem yield the separate linear output bound; no new machine dispatcher,
  proof-search limit or package-option change is needed.
- **Coq comparison:** read sibling `SourceAdapter.v` and
  `CompilerComplexity.v` only, including list-preserving source syntax and
  separate encoded-size/runtime bounds. Missing upstream source was fetched
  at pin `14b5f413d2fb7adecde79c5451b483f9a1af59a8` into the separate clean,
  read-only `/tmp/np-coq-complexity-20261117-dictionary` checkout.
  `theories/NP/SAT/SAT.v` retains list occurrences and counts clause/formula
  entries in its structural size measure. This comparison guides the shape
  of the retained-source contract; neither Coq terms nor its lambda-calculus
  costs serve as Lean evidence or binary/TM2 runtime bounds.
- **Verification/files:** root/Audit imports, six audits, README, ROADMAP and
  THEOREM_STATUS synchronized. First targeted build passed 1,489 jobs; full
  `lake build` passed 2,504 jobs. Both machine witnesses and the output-size
  theorem use only `propext`, `Classical.choice`, `Quot.sound`; the three
  semantic contracts are axiom-free. All 936 nonempty project reports use
  only those standard axioms, and eight reports are axiom-free. The 164-file
  Lean/config scan finds only the existing explanatory `proof_wanted` comment.
  Diff review and `git diff --check` passed. Commands after sourcing runtime
  `env.sh`: `python3 /tmp/np-run-20261117-dictionary.py prepare`,
  `python3 /tmp/np-run-20261117-dictionary.py build LeanNPHardness.FormulaDictionaryMachine`,
  `python3 /tmp/np-run-20261117-dictionary.py build`, and final `check`.
  Evidence: `/tmp/np-readiness-20261117-dictionary.json`,
  `/tmp/np-prepare-20261117-dictionary.log`,
  `/tmp/np-dictionary-target-v1.log`, `/tmp/np-dictionary-full-20261117.log`,
  `/tmp/np-dictionary-audits-20261117.json`, and
  `/tmp/np-dictionary-source-scan-20261117.json`.
- **Ending state:** verified increment ready for ordinary commit and push on
  tracking `main`; resulting hash and local/tracking/live-remote equality are
  recorded after push in run memory and the final report. No blocker for this
  increment. Siblings unchanged; no schedule changes or Raksasa access. Parent
  handles synchronization separately. Remote CI remains unverified.
- **Next experiment:** connect one literal to the retained dictionary using
  `DictionaryLookupEncoding.lookupComputableInPolyTime`, preserving its
  polarity and remaining formula contents. Specify the output encoding and
  charge loading/return transfers before lifting the lookup over counted
  clauses and formulas. Keep the existing unary index output distinct from
  a proved whole-formula unary re-encoding reduction.


## 2026-11-18 22:05 UTC — literal lookup with retained source and context

- **Start/scope:** `a2c1c73aa69b22ec9fdfbf910044843fb88ac9f0`, clean generated
  `work`. Read AGENTS, roadmap/status, prior journal, saved START and managed
  Cloud runtime guidance. Verified `solresol/lean-np-hardness`, sole checkout,
  clean state and equality/ancestry with fetched/live `origin/main`; preserved
  `work` and established tracking `main`. No concurrent local Lean researcher
  observed; live remote remained unchanged during the run. Fresh snapshot had
  no run memory, so created it and used the fetched journal for continuity.
- **Readiness:** sourced shared runtime `env.sh`, verified the deployed guarded
  runner, elan 4.2.4, absolute Lean 4.35.0
  (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Lake 5.0.0-src+eb6cafb.
  Toolchain/manifest/Lake-option hashes match the starting commit. Installed
  nine missing exact dependency URL/revision pairs only in this target's
  `.lake` under scoped authorization; all HEADs, origins and clean tracked
  sources verified before/after builds. Shared-cache toolchain and common
  dependency pins match; reused 2,325 archives without downloading. All nine
  direct Mathlib imports passed. Commands use `prepare.py`'s guarded runner:
  two Lean threads, 2 GiB reserve, 12 GiB process-group RSS, 30-minute limit.
  No guard fired; no pin changes, `lake update`, sibling setup or publication.
- **Checked increment:** `LiteralDictionaryMachine.lean` defines tagged packed
  literal/framed dictionary input and executable first-occurrence `lookup`.
  `computableInPolyTime` composes literal-variable extraction, pair-left
  dictionary retention and complete tagged lookup, returning the unary index
  or dictionary-length absence sentinel. `preservingComputableInPolyTime`
  returns that index and the exact source literal/dictionary from one input;
  polarity and dictionary repetitions survive. `withContextComputableInPolyTime`
  additionally retains independently encoded caller data, for example remaining
  formula data. Checked composition charges copying, conversion, lookup,
  loading, return transfers, cleanup and halting in the complete original
  tagged input length. Separate size lemmas bound the index by `N` and retained
  output by `2N`, also with context. `lookup_getElem?`, `lookup_eq_length_iff`,
  `lookup_denseIndex`, `lookup_lt_dictionary_length` and `retained_rename`
  supply first-occurrence, absence, in-range and sign-preserving semantics.
  This canonical tagged interface does not yet emit renamed unary literals,
  consume a literal from an arbitrary raw CNF suffix, or iterate over a formula.
- **Failures/API discovery:** the first target build rejected `variable` as a
  lambda binder (reserved keyword) and lacked the unary-encoding length lemma.
  Renaming the binder fixed parsing. Unfolding recursive `unaryEncodeNat` alone
  in the second attempt did not prove its length for a symbolic natural.
  A local structural induction supplies that equality in the size proof,
  avoiding the unrelated large `IntervalMachines` import. The third targeted
  build passes without new-module warnings. Existing `pairReductionComputableInPolyTime`
  transports literal-variable extraction while retaining the dictionary;
  `PairDuplication.retainInputComputableInPolyTime` retains polarity by keeping
  the exact packed source. No new dispatcher or elaboration-limit change needed.
- **Coq comparison:** read sibling `SourceAdapter.v` and `CompilerComplexity.v`
  only, including literal sign/variable decomposition, occurrence-preserving
  exact-width syntax and separate size/runtime contracts. Missing library source
  fetched at exact pin `14b5f413d2fb7adecde79c5451b483f9a1af59a8` into clean,
  read-only `/tmp/np-coq-complexity-20261118`. `theories/NP/SAT/SAT.v` evaluates
  the sign separately from the variable; `kSAT.v` counts all clause entries.
  This guides the retained-source contract only; Coq terms and lambda-calculus
  costs are not Lean evidence or binary/TM2 runtime bounds.
- **Verification/files:** root/Audit imports, twelve new audits, README, ROADMAP
  and THEOREM_STATUS synchronized. Targeted build passed 1,334 jobs; full
  `lake build` passed 2,505 jobs. Nine new reports use only `propext`,
  `Classical.choice`, `Quot.sound`; source retention, dense-index equality and
  semantic reconstruction are axiom-free. All 945 nonempty project audits use
  those standard axioms; eleven are axiom-free. The 165-file Lean/config scan
  finds only the existing explanatory `proof_wanted` comment. Diff review and
  `git diff --check` passed. Commands after sourcing runtime `env.sh`:
  `python3 /tmp/np-run-20261118.py prepare`,
  `python3 /tmp/np-run-20261118.py build LeanNPHardness.LiteralDictionaryMachine`,
  `python3 /tmp/np-run-20261118.py build`, and final `check`.
  Evidence: `/tmp/np-readiness-20261118.json`, `/tmp/np-prepare-20261118.log`,
  `/tmp/np-literal-dictionary-target-v{1,2,3}.log`,
  `/tmp/np-literal-dictionary-full-20261118.log`,
  `/tmp/np-literal-dictionary-audits-20261118.json`, and
  `/tmp/np-literal-dictionary-source-scan-20261118.json`.
- **Ending state:** verified increment prepared for ordinary commit/push on
  tracking `main`; exact resulting hash and local/tracking/live equality are
  recorded after push in run memory and final report. No blocker for this
  increment. Sibling repositories unchanged; no schedules or Raksasa access.
  Parent handles synchronization separately; remote CI unverified.
- **Next experiment:** assemble `CNF.Unary.encodeLiteral` from the unary result
  and the retained packed literal's sign, charging polarity extraction,
  projection and cleanup. Then load successive source frames into this tagged
  lookup interface while retaining the dictionary and unread stream, before
  connecting counted clause/formula traversal. Keep that machine re-encoding
  separate from the already checked semantic `retained_rename` equality.

## 2026-11-19 22:00 UTC (20 November Sydney) — emit a renamed unary literal

- **Start.** Fetched `solresol/lean-np-hardness` at
  `1e68f4f40ac9763673ad6e170c6e2176032dba41`. Generated `work` was clean,
  matched live `main`, and had one worktree. Preserved `work` and established
  tracking `main` after checking ancestry. Found no concurrent local build.
  Shared run memory was absent in this snapshot. Created it and used the
  fetched journal for continuity.
- **Readiness.** Verified deployed START and guard, sourced shared runtime
  `env.sh`, and checked elan 4.2.4, Lean 4.35.0 (`eb6cafb7290e`), Lake
  5.0.0-src+eb6cafb, plus toolchain, manifest and Lake option hashes against
  the starting commit. Installed all nine exact manifest revisions into the
  target's own `.lake`. All origins and HEADs matched the shared archive
  receipt and all tracked dependency sources were clean. Reused 2,325 cached
  files and checked all nine direct Mathlib imports. Expensive commands used
  the published guarded runner with two Lean threads, 2 GiB disk reserve,
  12 GiB process-group RSS cap and 30-minute limit per command.
- **Increment.** `LiteralRenameMachine.lean` adds `CNF.Unary.literalEncoding`,
  using the existing unary decoder on a singleton clause. A two-stack TM2
  pushes a mark per index symbol, skips the literal's unary length header,
  reads its packed low bit, drains the dictionary, and prepends the sign on
  exhaustion. An empty payload gives positive zero. `outputsInTime` supplies
  exactly `W + 1` steps in retained lookup symbols, including cleanup and
  halt. `assembly_steps_le` bounds this stage by `2N + 1` in the original
  tagged lookup input length. `assembleComputableInPolyTime` and `computableInPolyTime` package the
  postprocessor and its composition with preserving lookup. The latter
  starts from one tagged literal/dictionary pair and charges all intermediate
  transfers. `withContextComputableInPolyTime` carries an independent caller
  component. `rename_dense` identifies formula-dictionary renaming.
  `encode_length` gives one sign plus the first index or absence sentinel.
  `encode_length_le` bounds this by the original tagged input length.
- **Design comparison.** Sibling `SourceAdapter.v` and `CompilerComplexity.v`
  decompose signs and variables and separate size from time. Read exact
  upstream Coq pin `14b5f413d2fb7adecde79c5451b483f9a1af59a8` in a separate,
  read-only comparison checkout. `SAT.v` evaluates the sign independently,
  and `kSAT.v` counts literal occurrences. Lean's packed low bit and unary
  sign are justified by Lean declarations.
- **Proof experiments.** Repeated simplification of `Function.iterate_succ_apply`
  unfolded both the first step and the induction hypothesis's remaining run.
  A single `rw` exposes exactly one step. A definitional header-state
  reduction and an explicit rewrite of the canonical wire theorem resolved
  the other two initial goals. Mathlib's `unary_decode_encode_nat` already
  proves unary length by definitional equality.
- **Verification.** Imported the module in the root and Audit and updated the
  README, roadmap and theorem status. Final targeted build passed 1,335 jobs
  without new-module warnings. Full `lake build` passed all 2,506 jobs. Of
  965 axiom reports, 953 use only standard axioms and 12 are axiom-free.
  Eight of the nine new reports use only `propext`, `Classical.choice` and
  `Quot.sound`; `rename_dense` is axiom-free. The 166-file source/config scan
  found one pre-existing explanatory `proof_wanted` comment.
  Six executable guards passed, four running the concrete assembly machine
  through halt (both signs of zero, repeated entries, and absence). For the
  two semantic guards, use `encodeLiteral` directly so Boolean equality
  resolves over the concrete symbol alphabet. Final pins and dependency
  sources passed again. Logs and parsed audits are in
  `/tmp/np-rename-final-full-20261119.log`,
  `/tmp/np-rename-six-guards-20261119.log` and
  `/tmp/np-rename-verification-20261119.json`.
- **Ending state and next target.** Verified single-literal increment ready
  for ordinary commit and push on tracking `main`. Run memory records the
  resulting commit and remote comparison after push. Next, isolate one
  packed literal frame from a raw suffix, retain the reusable dictionary
  and unread input across the call, and charge loading and return. This
  supplies the body for counted traversal with source order and clause ends.

## 2026-11-20 22:17 UTC — rename one packed frame with a reusable dictionary

- **Start and readiness.** Clean generated `work` and fetched `origin/main`
  both pointed to `d57008f626cbce7c95df8ad093539867847c3989`. Preserved
  `work`, checked ancestry and established tracking `main`. Found one
  worktree and no competing build. The snapshot had no run memory, so this
  journal supplied continuity. Verified the deployed Start instructions,
  sourced the shared runtime and used its absolute Lean 4.35.0 and Lake
  5.0.0-src+eb6cafb with elan 4.2.4. Toolchain, manifest and Lake options
  matched the starting commit. Installed the nine exact dependency revisions
  in this checkout; URLs and revisions matched the shared archive receipt.
  Reused 2,325 cached artifacts and checked all nine direct Mathlib imports.
  Costly commands used the published guard with two Lean threads, 2 GiB
  disk reserve, 12 GiB process-group RSS and a 30-minute limit.
- **Result.** New `LiteralRenameStep.lean` isolates a leading packed frame
  with `FrameMove`, copies the right-tagged dictionary directly into the
  private input with `copyAll`, then prepends the left-tagged frame.
  `load_exits` takes exactly `6F + 4D + 6` steps in full frame/dictionary
  bit lengths. `routine_exits` calls the checked renamer and transfers its
  `R` result symbols to the accumulator in `2R + 1` more steps. The return
  transfer stores the processed prefix in reverse, so a later loop can
  traverse left to right and restore order once. `bounded_exits` and the
  concrete `literal_exits` give `P(N) + 8N + 7` for the renamer's polynomial
  `P` and `N = F + D`. The framed dictionary and unread suffix survive each
  call, with scratch and private stacks empty. `clause_head_exits` identifies
  the updated prefix with dense renaming and retains every remaining frame.
- **Design comparison.** Read sibling `SourceAdapter.v` on exact-three
  occurrence counts and `CompilerComplexity.v` on literal/clause sizes.
  In a separate read-only checkout of the sibling's Coq complexity pin
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8`, `SAT.evalClause_step_inv`
  decomposes a head occurrence and tail; `kCNF_clause_length` counts all
  entries. The Lean stack contracts and costs were proved using TM2 routines.
- **Proof experiments.** Inferring list append from projected encoding
  alphabets failed at the raw-bit boundary. Stating the input with
  `BinaryNatLists.encodeNat` and `encodeNatList` makes the Boolean alphabet
  explicit; the mapped wire equality connects it to the private input.
  Constructor disjointness handles dependent stack indices where `decide`
  rejected the free machine parameter. Unfolding `haltList` on its output
  index cancels the return alphabet equivalence.
- **Checks.** Root and Audit import the module; README, ROADMAP and
  THEOREM_STATUS record the checked interface. The targeted build passed
  1,339 jobs without new-module warnings. Full `lake build` passed 2,507.
  All five new axiom reports use only `propext`, `Classical.choice` and
  `Quot.sound`. All 970 project reports were checked, including 12 axiom-free
  reports. The 167-file source/config scan found one historical `proof_wanted`
  comment. A separate Lean example sequenced three calls on dictionary
  `[4, 0, 4]`: positive zero, negative four (first duplicate), and absent
  positive nine. It checked the exact accumulated symbols, retained dictionary
  and trailing incomplete frame header. Its local witness alias needs the
  same `noncomputable` annotation as the bundled renamer. Final pin and
  tracked-dependency checks passed. Evidence in this task is under
  `/tmp/np20-{step4,full,reuse-final}.log` and `/tmp/np20-verified.json`.
- **Ending state and next target.** The pre-commit fetch still matched the
  starting HEAD. This entry accompanies the verified code in the ordinary
  commit to tracking `main`; the run memory records the final local,
  tracking and live refs. No blocker for this step. Next, extend the
  layout with a literal-count stack and use the clause-head invariant in
  a bounded loop. Emit one clause terminator after exhaustion, including
  the zero-count case, before lifting to formulas.

## 2026-11-21 22:05 UTC (22 November Sydney) — count and terminate one renamed clause

- **Start.** The snapshot's clean generated `work` at
  `d57008f626cbce7c95df8ad093539867847c3989` was an ancestor of fetched
  `solresol/lean-np-hardness` main at
  `4cb23a6466865b2419c631db1b9d52802e1480c4`. Preserved `work` and
  established tracking `main` after checking ancestry, local state and the
  live ref. One worktree and no competing local Lean build. Created the
  missing run memory and used the fetched journal for continuity.
- **Readiness.** Verified the saved Start deployment and guarded runner.
  Sourced the shared runtime and used its exact Lean 4.35.0
  (`eb6cafb7290e`), Lake 5.0.0-src+eb6cafb and elan 4.2.4. Toolchain,
  manifest and Lake options matched the starting commit. All nine origins
  and revisions matched the shared archive receipt. Installed those pins in
  the target's own `.lake`, reused 2,325 cached artifacts and checked all
  nine direct Mathlib imports. The published runner enforced two Lean
  threads, a 2 GiB disk reserve, 12 GiB process-group RSS and 30 minutes
  per command. Final pins and tracked dependency sources passed again.
- **Result.** New `ClauseRenameMachine.lean` extends the single-literal
  layout with a remaining-count stack. `ClauseRename.clause_exits` consumes
  one mark and packed frame per occurrence and extends the reverse-stored
  prefix by the exact unary encoding of the renamed clause. The dictionary
  and arbitrary unread bits survive. The empty test and final terminator
  push cost exactly two steps, including for an initially empty clause
  (`empty_exits`). `dense_clause_exits` specializes the result to the
  formula dictionary. In total body and dictionary bits `N`, the bound is
  `N * (Q(N) + 2) + 2` for the literal-step polynomial `Q`. This
  interface starts with the decoded count.
- **Comparison.** Read the sibling's `SourceAdapter.v` and
  `CompilerComplexity.v`. Its exact-width compiler counts occurrences.
  The separately fetched, read-only Coq complexity checkout at
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8` gives empty disjunction and
  empty conjunction different semantics in `SAT.v`, and `kCNF_clause_length`
  in `kSAT.v` counts repeated entries. These distinctions motivate preserving
  the empty-clause boundary. All execution and time proofs here use Lean TM2.
- **Proof experiments.** The first targeted build left a routine equality
  ahead of the stack equality in the terminator proof. Unfolding `finish`
  before applying the one-step push contract exposed the stack goal. Rewriting
  the reversed singleton terminator also required `List.nil_append` to
  normalize the output on the two sides. The existing
  `CertificateMembershipLoop.length_le_body_length` applied to packed literal
  codes bounds the count even for positive zero. This avoids bringing 47
  additional project modules into the literal renamer's import closure.
- **Checks and files.** Added the root import and three audits in
  `LeanNPHardness/Audit.lean`; updated README, ROADMAP and THEOREM_STATUS.
  Final targeted build passed 1,340 jobs without new-module warnings; full
  `lake build` passed 2,508. All 973 axiom reports use only `propext`,
  `Classical.choice` and `Quot.sound`, including 12 axiom-free results.
  The scan of 168 Lean sources/config files found only the historical
  `proof_wanted` comment at `PolytimeReduction.lean:43`. Two further Lean
  examples checked consecutive empty clauses (two distinct terminators in
  four steps) and a four-occurrence clause with repeated negative literals,
  positive zero, a duplicate dictionary entry, an absent variable and an
  unread incomplete frame header. Logs and parsed checks are in
  `/tmp/np22-{target2,full,examples}.log` and `/tmp/np22-verification.json`.
- **Ending state.** A pre-commit fetch confirmed the live branch and tracking
  ref still matched the starting commit. This entry accompanies the verified
  increment on tracking `main`. Run memory records the final local, tracking
  and live refs after the ordinary push. No blocker for the counted body.
- **Next experiment.** Connect the canonical binary clause-count frame to
  this loop. Isolate the leading count frame for `CountHeader.natural_exits`,
  charge moving the unary marks into the remaining-literal stack, and keep
  the dictionary, prior output and following input in place. The numeric
  count is bounded by the canonical body length. Then lift the complete
  clause routine under an independent formula count.

## 2026-11-22 22:12 UTC — dense renaming from the binary clause header

- **Start.** The clean generated `work` at
  `d57008f626cbce7c95df8ad093539867847c3989` was an ancestor of fetched
  `solresol/lean-np-hardness` main at
  `9910107ed7440114228db095ff8e843a357fe82a`. Preserved `work` and
  established tracking `main` after checking ancestry, live refs, the sole
  worktree and local processes. The fresh snapshot lacked run memory.
  Created it and used the fetched journal to confirm the counted-body result.
- **Readiness.** Verified the saved Start deployment, sourced the published
  runtime, and checked elan 4.2.4, absolute Lean 4.35.0 (`eb6cafb7290e`),
  Lake 5.0.0-src+eb6cafb, and the toolchain, manifest, and Lake option hashes
  against the starting commit. Installed all nine exact manifest revisions in
  the target's own `.lake`. Every origin and pin matched the archive receipt.
  Reused 2,325 cached artifacts and checked all nine direct Mathlib imports.
  Costly commands used the published guard with two Lean threads, 2 GiB disk
  reserve, 12 GiB process-group RSS and a 30-minute limit per command.
  Final pin, origin and clean tracked dependency checks passed.
- **Result.** `MachineRoutineStackMap.lean` proves `Routines.StackMap.exits`:
  assigning stack addresses and symbol equivalences preserves exact execution
  when the caller representation respects reads and writes.
  `FramedClauseRenameMachine.lean` uses it to run the existing count decoder
  directly on the clause loop's input, scratch and count stacks. This removes
  the need for the transfer considered in the previous entry. `header_exits`
  retains arbitrary dictionary, output and unread contents. `clause_exits`
  and `dense_clause_exits` consume the complete framed clause, including its
  binary header, and append the renamed clause to the reverse-stored prefix.
  With full clause and dictionary bit length `N` and counted-body polynomial
  `C`, the bound is `N * (5N + 8) + 3 + C(N)`. `empty_exits` consumes the
  one-bit zero header and writes one terminator in exactly five steps.
- **Comparison.** Read sibling `SourceAdapter.v` and `CompilerComplexity.v`
  on list occurrences and their encoded-size bounds. Checked the separate
  read-only Coq complexity checkout at the sibling's pin
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8`. Its `SAT.size_clause`
  and `kCNF_clause_length` count every literal entry. The Lean runtime
  proof uses `CountedClause.count_le_body_length` to bound the decoded count
  by actual consumed bits, even for repeated zero literals.
- **Proof experiments.** Section arguments to the recursive statement mapper
  are implicit inside its definition. Use bare recursive calls there, and
  explicitly include the read/write hypotheses in the simulation lemmas.
  For `pop`, simplify the inverse-mapped head before rewriting the mapped
  tail. At each concrete stack address, change the symbol map to `List.map id`
  before handling the dependent update. For the composed time bound, combine
  header and body inequalities with `Nat.add_le_add` directly. Arithmetic
  reflection treated the lambda-wrapped polynomial evaluation as a separate
  term. Final targeted build passed 1,474 jobs with no new-module warnings.
- **Verification and files.** Added root and Audit imports, five axiom audits,
  and updated README, ROADMAP and THEOREM_STATUS. Full `lake build` passed
  2,510 jobs. All five new declarations use only `propext`, `Classical.choice`
  and `Quot.sound`. All 978 audit reports passed, including 12 axiom-free
  reports. The only scan match across 170 Lean files was the historical
  `proof_wanted` comment in `PolytimeReduction.lean`. Two Lean examples
  checked adjacent empty clauses in exactly ten steps, and an empty clause
  followed by a four-occurrence clause with repeated negatives, zero, an
  absent variable, a duplicate dictionary entry and an unread partial header.
  Task evidence is in `/tmp/np22-target7.log`, `/tmp/np22-framed-full.log`,
  `/tmp/np22-framed-examples.lean` and `/tmp/np22-framed-verified.json`.
- **Ending state and next experiment.** Pre-commit fetch, tracking ref and
  live main still matched the starting commit. This entry accompanies the
  verified changes on tracking main. The exact ordinary push and ref check
  are recorded in run memory. Next add an outer remaining-clause stack and
  lift the complete clause routine under it. Pop one mark per clause and
  prove the accumulated unary prefix across empty and repeated clauses.
  Source-order restoration and standalone formula re-encoding follow.

## 2026-11-23 UTC — dense renaming of a counted list of framed clauses

- **Start.** The generated `work` at `d57008f626cbce7c95df8ad093539867847c3989`
  was clean and an ancestor of live `solresol/lean-np-hardness` main at
  `17ffc34aa5e5d5e4acaf9581cad47e07205b0af0`. Preserved `work` and
  established tracking `main` at the fetched tip. One worktree and no
  competing local build. Created the missing run memory and took continuity
  from the fetched journal.
- **Readiness.** Used the managed Cloud runtime skill and verified deployed
  `START.md` and its helpers. The executor had no separately listed Start
  skill. Sourced the shared runtime and verified elan 4.2.4, Lean 4.35.0
  (`eb6cafb7290e`), Lake 5.0.0-src+eb6cafb and the unchanged toolchain,
  manifest and Lake options against the starting commit. Installed all nine
  exact manifest revisions in this checkout's own `.lake`. Origins and
  revisions matched the shared receipt. Reused 2,325 cached files and checked
  all nine direct Mathlib imports. Used the published process-group runner
  with two Lean threads, 2 GiB disk reserve, 12 GiB RSS and 30 minutes per
  command. Final pins and tracked dependency sources passed again.
- **Increment.** `ClauseListRenameMachine.lean` lifts the complete-clause
  routine beneath an outer count stack. `ClauseListRename.clauses_exits`
  consumes the body with an arbitrary supplied dictionary and retains the
  exact unread suffix. `dense_clauses_exits` appends the unary encoding of
  `formula.denseRename` to a reverse-stored prefix. One mark per clause
  pays for a pop and test, and the last test costs one. In combined formula
  body and dictionary bits `N`, the bound is `N * (P(N) + 2) + 1` for the
  complete-clause polynomial `P`. `empty_exits` takes one step.
  `empty_clauses_exits` consumes exactly `k` zero headers and emits exactly
  `k` boundaries in `7k + 1` steps.
- **Comparison and proof details.** Read sibling `SourceAdapter.v` and
  `CompilerComplexity.v` on list structure and size. The separate read-only
  comparison checkout at the documented Coq complexity pin
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8` defines `SAT.size_cnf`
  with a contribution from each clause, including an empty one, and
  `kCNF_clause_length` counts every literal occurrence. The Lean time proof
  uses `CountedFormula.count_le_body_length` to charge the outer marks to
  actual source bits. In the induction step, give polynomial monotonicity an
  explicit evaluation inequality before `omega` so it recognizes both
  terms. For consecutive empty clauses, `List.replicate_succ'` extends the
  output on the right and `List.nil_append` closes the resulting suffix goal.
- **Checks.** Added root and Audit imports and four axiom reports, and
  synchronized README, roadmap and theorem status. Targeted build passed
  1,476 jobs without new-module warnings. Full `lake build` passed 2,511
  jobs. All four new results use only `propext`, `Classical.choice` and
  `Quot.sound`. All 982 audit reports passed, including 12 axiom-free results.
  The 171-file source/config scan found only the historical `proof_wanted`
  comment in `PolytimeReduction.lean:43`. Four additional Lean examples
  checked the exact zero- and two-empty-clause runs and explicit output for
  adjacent empty clauses followed by repeated nonempty clauses. Both a
  duplicate dictionary with an absent variable and the formula dictionary
  were checked with a prior prefix and an unread partial header. Qualify
  `Sym.endClause` inside append chains in standalone examples.
- **Ending state and next experiment.** The pre-commit fetch and live main
  still matched the starting commit. This entry accompanies the verified
  increment on tracking main. Run memory records the exact commit, push and
  live ref comparison. Next decode the canonical outer binary count into
  the new counter and compose that run with `clauses_exits` using
  `CountedFormula.encode_eq`. Bound the count by the body length, then
  restore the unary output to source order for standalone conversion.

## 2026-11-24 UTC — dense renaming from the formula's binary clause count

- **Start.** Live `solresol/lean-np-hardness` main was
  `c30dbda74e47d795ce23512ef6ae34ad63bf3ade`. The sole local worktree
  was clean on generated `work` at `d57008f626cbce7c95df8ad093539867847c3989`.
  Verified ancestry, preserved that branch, and established tracking `main`
  at the fetched tip. No competing local Lean build was present. The fresh
  snapshot lacked run memory, so created it and used the fetched journal.
- **Readiness.** Read the managed Cloud runtime skill and deployed `START.md`.
  The skill catalog had no separate Start entry. Verified the deployment,
  sourced the published runtime, and checked elan 4.2.4, absolute Lean
  4.35.0 (`eb6cafb7290e`) and Lake 5.0.0-src+eb6cafb. The toolchain,
  manifest and Lake options matched the starting commit and the snapshot.
  Installed the nine pinned Git dependencies only in the target's own
  `.lake`. All nine origins and revisions matched the archive receipt.
  Reused 2,325 cached artifacts with no archive downloads, and checked the
  nine direct Mathlib imports. Used the published runner with two Lean
  threads, 2 GiB disk reserve, 12 GiB process-group RSS limit and 30 minutes
  per command.
- **Result.** In `FramedFormulaRenameMachine.lean`, `header_exits` reads
  the canonical binary clause count directly into the outer traversal
  counter. `formula_exits` consumes the complete formula with an arbitrary
  dictionary, preserves that dictionary and the unread suffix, and appends
  the unary renaming to the reverse-stored prefix. For complete formula and
  dictionary bit length `N` and clause-list traversal polynomial `T`, it
  costs at most `N * (5N + 8) + 3 + T(N)` steps. `dense_formula_exits`
  specializes to the formula's dictionary and uses `4B + 1` for `N`,
  where `B` is the original encoded size. Dictionary preparation is a
  separate machine. `empty_exits` consumes only the zero header in exactly
  four steps, preserving an arbitrary existing output.
- **Comparison and proof.** Read sibling `SourceAdapter.v` and
  `CompilerComplexity.v`, including `formula_length_le_size`. The separate
  read-only complexity-library checkout at the sibling's pin
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8` defines `SAT.size_cnf`
  with a contribution for every clause, including an empty one.
  In Lean, `CountedFormula.count_le_body_length` charges the numeric count
  to actual source bits. Applying `StackMap.exits` to the entire checked
  clause header redirects one counter address, preserves its step count
  and keeps the literal counter empty. Factored the existing three-step
  zero-header run into `FramedClauseRename.zero_header_exits`. The first
  target build passed without warnings in the changed modules.
- **Verification.** Added the module to the root and Audit and synchronized
  README, roadmap and theorem status. Targeted build passed 1,481 jobs and
  full `lake build` passed 2,512. All five new audits use only `propext`,
  `Classical.choice` and `Quot.sound`. All 987 project audits passed,
  including 12 axiom-free results. The 172-file source/config scan found
  only the existing `proof_wanted` comment at `PolytimeReduction.lean:43`.
  Three additional Lean examples checked the exact zero-count stop and
  explicit output for a four-clause formula with repeated clauses and
  literals, empty clauses, a prior output prefix and an unread partial
  header. Tested both the formula dictionary and a duplicate dictionary
  with an absent variable. No failed proof experiment or resource guard.
  Final pin, origin and tracked dependency checks passed. Build, examples
  and parsed audits are in `/tmp/np24-{target,full,examples}.log` and
  `/tmp/np24-verified.json`.
- **Ending state and next target.** Pre-commit fetch and live ref both
  confirmed the starting main tip. This entry accompanies the checked
  increment on tracking main. Run memory records the resulting commit and
  live ref check after push. No blocker for this increment. Next start with
  an empty reverse-output stack and move its unary symbols onto a dedicated
  caller output stack. `moveAll_exits` charges exactly `2L + 1` steps for
  `L` emitted symbols, and `Formula.denseRename_unary_length_le` bounds
  `L` in the original formula bits. Preserve any caller output suffix.

## 2026-11-25 UTC (26 November Sydney) — source-order dense unary output

- **Start.** Live main of `solresol/lean-np-hardness` matched
  `6f37152a857c002ce2bd34bb55bffc8f92295624`. The sole worktree was
  clean on generated `work` at `d57008f626cbce7c95df8ad093539867847c3989`.
  Checked its ancestry, kept that ref and established tracking `main` at
  the fetched tip. No other local Lean build was active. The fresh
  snapshot lacked run memory, so created it and used the fetched journal.
- **Readiness.** Read the managed runtime skill and the deployed Start
  instructions. Verified the shared setup hashes and sourced the published
  runtime. Elan 4.2.4 supplied absolute Lean 4.35.0 (`eb6cafb7290e`) and
  Lake 5.0.0-src+eb6cafb. Toolchain, manifest and Lake configuration
  matched both the snapshot and starting commit. Installed the nine exact
  Git pins in this checkout's own `.lake`, checked origins and clean
  dependency sources, reused 2,325 cached artifacts without downloads,
  and checked all nine direct Mathlib imports. Expensive commands used the
  published guard with two Lean threads, 2 GiB disk reserve, 12 GiB
  process-group RSS and 30 minutes per command.
- **Result.** `OrderedFormulaRenameMachine.lean` adds one caller output
  stack. `OrderedFormulaRename.restore_exits` transfers an arbitrary word
  from the reverse buffer in exactly `2L + 1` steps for `L` symbols.
  `formula_exits` runs the framed renamer with an arbitrary supplied
  dictionary and prepends the resulting unary word to the caller output.
  Both suffixes and the dictionary survive, and the buffer and counters
  finish empty. `dense_formula_exits` specializes to the formula dictionary.
  If `P` is the framed traversal polynomial and `B` the original formula
  bit length, the time bound is `P(4B + 1) + 2B(B + 1) + 1`.
  `empty_exits` gives exactly five steps for zero clauses.
- **Comparison and proof.** The sibling's `SourceAdapter.v` preserves
  repeated literal entries, and `CompilerComplexity.v` proves
  `clause_observations_map` for source-order traversal. The separate
  read-only Coq complexity checkout at the documented pin
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8` counts each literal
  occurrence and clause in `SAT.size_cnf`. The Lean proof lifts the
  traversal with `extend_exits`, uses `moveAll_exits` for the exact
  transfer, and applies `Formula.denseRename_unary_length_le` for cost.
  The initial alphabet alias left `Sym` ambiguous with mathlib's
  symmetric power. Qualifying `CNF.Unary.Sym` resolved the build.
- **Verification.** Added the root import, four Audit declarations and
  synchronized README, roadmap and theorem status. Targeted build passed
  1,482 jobs with no new-module warnings. Full `lake build` passed 2,513
  jobs. All four new declarations use only `propext`, `Classical.choice`
  and `Quot.sound`. Checked all 991 axiom reports, including 12 axiom-free
  results. The 173-file source/config scan found only the existing
  `proof_wanted` comment at `PolytimeReduction.lean:43`. Four concrete
  examples checked a non-palindromic seven-step transfer, the five-step
  empty formula, explicit output for repeated literals and clauses with
  empty clauses on both ends, and a duplicate dictionary with one absent
  variable. All retained nonempty caller suffixes. Final pin, origin and
  tracked dependency checks passed. Build and audit evidence is in
  `/tmp/np26-full.log`, `/tmp/np26-examples.lean` and
  `/tmp/np26-verified.json`.
- **Ending state and next target.** Pre-commit fetch and the live main ref
  still matched the starting tip. This entry accompanies the verified
  increment on tracking main. Run memory records the resulting commit and
  live-ref verification. The next experiment is a tagged input loader
  for the pair from `FormulaDictionary.preservingComputableInPolyTime`:
  route left dictionary bits and right formula bits to their respective
  stacks in original order, measuring the steps in their combined length.
  Canonical dictionary cleanup and halting follow the ordered traversal.

## 2026-11-26 UTC — load the tagged dictionary and formula for dense renaming

- **Start.** Fetched `solresol/lean-np-hardness` main at
  `c1e53e2ebb4054bd606c2330dbc5db7efa5d04e1`. The single clean worktree
  was on generated `work` at `d57008f626cbce7c95df8ad093539867847c3989`.
  Verified ancestry, preserved `work` and established tracking `main`.
  Found no concurrent local Lean build. The snapshot lacked run memory, so
  created it and used the fetched journal for continuity.
- **Readiness.** Read the managed Cloud runtime skill and deployed `START.md`.
  Verified the deployment and sourced the published runtime. The toolchain,
  manifest and Lake option hashes agreed with both starting revisions.
  Checked elan 4.2.4, absolute Lean 4.35.0 (`eb6cafb7290e`) and Lake
  5.0.0-src+eb6cafb. Installed the nine pinned dependencies in this target's
  own `.lake`, verified their origins and revisions against the archive
  receipt, and checked tracked dependency sources. Reused 2,325 local
  archives and checked all nine direct mathlib imports. Guarded commands
  used two Lean threads, a 2 GiB disk reserve, a 12 GiB process-group RSS
  cap and a 30-minute limit.
- **Result.** `TaggedFormulaRenameMachine.lean` maps the six addresses of
  `TaggedFramedListCons.load` onto the ordered renamer using `StackMap.exits`.
  `load_exits` routes left dictionary bits and right formula bits onto the
  traversal's own stacks in source order, preserves a caller output suffix,
  and takes exactly `3N + 3` steps in the combined bit length. Both empty
  words and repeated bits are covered. `prepared_load_exits` identifies the
  actual wire from `FormulaDictionary.prepare`. `formula_exits` composes
  the loader and traversal for any supplied dictionary, including duplicates
  and absent variables. `dense_formula_exits` starts with the prepared pair
  and adds at most `12B + 6` steps to the ordered traversal polynomial in
  the original formula bit length `B`. It retains the dictionary on exit.
- **Comparison and proof.** The sibling's `SourceAdapter.v` preserves
  repeated list entries and `CompilerComplexity.v` gives source-order
  traversal via `clause_observations_map`. The Coq library's
  `sat_verifierb_time_bound` charges a paired input via `size_prod`. Read
  it at the sibling's exact pin `14b5f413d2fb7adecde79c5451b483f9a1af59a8`
  in a separate read-only checkout. The Lean step count comes from the
  checked loader and its read/write-preserving stack map. A minimal probe
  showed that typeclass search found decidable equality on the ordered
  stack family but failed on its additional sum with Unit. Binding the
  existing component instance before constructing the sum resolved this.
  For a selected stack update, expose `word = word.map id` after splitting
  the addresses. Rewriting the pair length with its named encoding theorem
  keeps the loaded word definitionally equal to the traversal input.
- **Verification.** Added root and Audit imports, four axiom queries, and
  updated the README, roadmap and theorem status. Targeted build passed
  1,500 jobs without new-module warnings. Full `lake build` passed all
  2,514 jobs. All 995 axiom reports passed, including 12 axiom-free reports.
  The four new results use only `propext`, `Classical.choice` and
  `Quot.sound`. Scanning 174 Lean source/config files found only the earlier
  explanatory `proof_wanted` comment at `PolytimeReduction.lean:43`.
  Seven concrete examples checked empty and one-sided raw pairs, unequal
  non-palindromic words, the two one-bit headers for the empty formula and
  dictionary, and explicit unary outputs with repeated and absent variables.
  An eighth check reduced the mapped loader instructions themselves over
  four tagged bits. At step 15 the routine had exited, the tagged stack
  was empty, both words were in source order and the output suffix survived.
  Final pin, origin and clean tracked-source checks passed. Evidence is in
  `/tmp/np27-full.log`, `/tmp/np27-verified.json`, `/tmp/np27-examples.lean`
  and `/tmp/np27-direct.lean`.
- **Ending state and next target.** Pre-commit fetch and live main still
  matched the starting revision. This entry accompanies the verified code
  on tracking main. Run memory records the commit and live ref after push.
  Next drain the retained dictionary with `drain_exits`, specialize to
  empty caller output, and prove the canonical halting layout. To package
  a polynomial-time adapter on all pairs, bound each unary index by the
  supplied dictionary length, including the absence sentinel. The adapter
  can then compose with `FormulaDictionary.preservingComputableInPolyTime`.

## 2026-11-27 UTC — standalone polynomial-time dense renaming

- **Start.** Fetched `solresol/lean-np-hardness` main at
  `95a9648bd21cf8a70e104d34844cdc74e210dd8f`. The single clean worktree
  started on generated `work` at `d57008f626cbce7c95df8ad093539867847c3989`.
  Checked ancestry and preserved that branch before establishing tracking
  main. No concurrent local build was active. Created the absent snapshot
  memory and used the fetched journal.
- **Readiness.** Verified the deployed START and guarded runner, sourced
  the published runtime, and matched toolchain, manifest and Lake option
  hashes at both starts. Checked elan 4.2.4, Lean 4.35.0 at `eb6cafb7290e`
  and Lake 5.0.0-src+eb6cafb. Installed the nine exact manifest revisions
  into this target's own `.lake`, matching archive receipt, origins and clean
  tracked sources. Restored 2,325 cached files locally and checked the nine
  direct mathlib imports. Guarded builds used two Lean threads, 2 GiB disk
  reserve, 12 GiB process-group RSS and a 30-minute per-command limit.
- **Result.** In `DenseFormulaRenameMachine.lean`, `cleanup_exits` drains
  a dictionary of D bits in exactly 2D + 1 steps, preserving the ordered
  output and both input stacks. On an arbitrary encoded pair of N bits,
  `output_length_le` bounds the unary word by N(N + 1). First lookup on
  absence emits dictionary length, whose extra sign fits because the formula
  header occupies at least one bit. `routine_exits` and `outputsInTime` give
  a clean canonical halt within P(N) + 2N(N + 1) + 5N + 5 steps for the
  framed traversal polynomial P. `pairComputableInPolyTime` packages the
  tagged machine. `computableInPolyTime` composes it with preserving
  dictionary preparation and computes `CNF.Formula.denseRename` from a
  single binary formula to unary CNF in polynomial time in original input
  bits. The separate satisfiability and exact-width results already exist.
  Added root and Audit imports, six axiom queries, and updated the theorem
  status, roadmap and README.
- **Comparison and proof.** Read the sibling's `SourceAdapter.v` and
  `CompilerComplexity.v` for variable and encoded-list bounds. At its pin
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8`, read `SAT_inNP.v` in a
  separate read-only checkout. Its `evalCnf_poly` charges clause-level
  computations in the full encoded pair size. Here Lean's
  `encode_length_le_of_vars_lt` and `List.idxOf_le_length` include the
  absent-variable case. The first drain proof tried stack extensionality on
  the cost equality generated by `convert`. Closing that definitional
  equality with `rfl` leaves only the stack update. The concrete input and
  output stack layouts then reduce by cases on addresses.
- **Verification.** Targeted build passed 1,501 jobs without warnings from
  the new module. Full `lake build` passed 2,515 jobs. Matched all 1,001
  axiom reports to their queries, including 12 axiom-free reports. The six
  new declarations use only `propext`, `Classical.choice` and `Quot.sound`.
  The 175-file scan found only the existing explanatory `proof_wanted`
  comment at `PolytimeReduction.lean:43`. Eight Lean examples passed,
  including direct reduction of the three-bit drain at steps six and seven,
  the empty dictionary and formula, duplicate dictionary entries, the
  absence sentinel, nontrivial dense ordering, and repeated literals and
  clauses separated by empty clauses. Both tagged and composed machines
  produced the specified concrete words by their canonical output contracts.
  Checked pins, origins and clean tracked dependency sources again. Evidence
  is in `/tmp/np28-full.log`, `/tmp/np28-examples.lean`, and
  `/tmp/np28-verified.json`.
- **Ending state and next target.** Pre-commit remote comparison still
  matched the starting main. This journal entry accompanies the verified
  increment on tracking main. Shared run memory records the resulting commit
  and live remote comparison. Next construct the binary-to-unary SAT and
  exact-3-SAT polynomial many-one reductions from the new single-input
  machine and `satisfiable_denseRename` / `exactKSAT_denseRename`.

## 2026-11-28 UTC (29 November Sydney) — binary and unary SAT reductions

- **Start.** Verified `solresol/lean-np-hardness`. The clean, single worktree
  started on generated `work` at `d57008f626cbce7c95df8ad093539867847c3989`,
  eight commits behind main with none ahead. Preserved that ref and opened
  tracking `main` at fetched `234b472475c5c4b04b580fa955aea89a392f86e2`.
  No concurrent local build was active. Created the missing snapshot memory
  and used the fetched journal to select its pending language reductions.
- **Readiness.** Verified deployed START and guard, sourced runtime env.sh,
  and checked the toolchain, manifest and Lake options against both starting
  revisions. Used elan 4.2.4, Lean 4.35.0 (eb6cafb7290e) and Lake
  5.0.0-src+eb6cafb. Installed the nine pinned dependency checkouts into
  this target's own .lake, verified their origins, HEADs and clean tracked
  files against the manifest and archive receipt, restored 2,325 cached
  files, and tested all nine direct mathlib imports. Builds used the shared
  guard with two Lean threads, 2 GiB disk reserve, 12 GiB process-group RSS
  and a 30-minute limit per command.
- **Result.** In `DenseFormulaRenameMachine.lean`, `satReduction`,
  `exactKReduction` and `exactThreeReduction` package the checked machine
  and orient the existing renaming biconditionals from source to target
  with `Iff.symm`. Time is polynomial in original binary input bits, even for
  sparse variable names. `UnaryCNF.lean` introduces `encodedUnaryExactKSAT`
  using the existing positive-width guard. In `BinaryConvertMachine.lean`,
  `exactKReduction` supplies the reverse reduction by the identity on
  formulas. The prior exact-three interface specializes it at three. Both
  directions preserve membership for every fixed width, including zero.
  Updated `Audit.lean`, README, ROADMAP and THEOREM_STATUS.
- **Comparison.** Read the Coq sibling's `SourceAdapter.v` and `Hardness.v`
  alongside `theories/NP/SAT/kSAT.v` and `theories/Complexity/NP.v` from
  its pinned library at `14b5f413d2fb7adecde79c5451b483f9a1af59a8` in
  a separate read-only checkout. Exact width counts list entries and
  requires positive k. The Coq reduction bundles a map, time proof, and
  membership equivalence. Lean supplies each field using its own proofs.
- **Checks.** Full `lake build` passed 2,515 jobs. All 1,006 audit queries
  matched their output, with 12 axiom-free reports. All five new queries
  report only `propext`, `Classical.choice` and `Quot.sound`. The 175-file
  source/config scan found only the existing explanatory `proof_wanted`
  comment at `PolytimeReduction.lean:43`. Eleven additional Lean examples
  passed, covering repeated clauses and literals, sparse names, the exact
  unary word, acceptance and rejection, width zero, the two-way map and
  the raw decoder. The initial probe omitted the formula argument before
  taking `.mpr` of `satisfiable_iff_exists_eval`. Supplying it fixed the
  probe. Final pin, dependency and whitespace checks passed. Verification
  evidence is in `/tmp/np29-full.log`, `/tmp/np29-examples.lean` and
  `/tmp/np29-verified.json`.
- **Ending state and next experiment.** Pre-commit live main matched the
  starting main revision. This entry accompanies the verified increment on
  tracking main. Run memory records the exact commit and remote comparison.
  For raw-input validation, start with one canonical natural frame and an
  arbitrary suffix. The checked example
  `Formula.decode (BinaryNatLists.frame [false] ++ [false, false]) = some [[], []]`
  differs from the canonical encoding of those two empty clauses. Check for
  an empty payload or a final true bit before accepting the framed natural.

## 2026-11-29 UTC (30 November Sydney) — strict decoding of one raw natural frame

- **Start and readiness.** Verified `solresol/lean-np-hardness` and one clean
  worktree. Generated `work` at `d57008f626cbce7c95df8ad093539867847c3989`
  was nine commits behind live main with none ahead. Preserved it and opened
  tracking `main` at `c3a01a4e34e82bf6e302c0ac79a7b5fa221ef716`. No concurrent
  local build was active. Created the absent shared run memory and used the
  fetched journal's malformed outer count as the regression case. Verified
  deployed START and guard, sourced runtime env.sh and matched the toolchain,
  Lake options and manifest against both commits. Installed all nine exact
  dependency revisions in this target's own .lake and verified their origins
  and clean tracked files. Restored 2,325 existing cached files and checked
  the nine direct mathlib imports. Elan 4.2.4, Lean 4.35.0 (eb6cafb7290e)
  and Lake 5.0.0-src+eb6cafb matched the published runtime. Guarded commands
  used two Lean threads, a 2 GiB disk reserve, a 12 GiB process-group RSS
  limit and a 30-minute timeout.
- **Result.** New module `CanonicalNatFrame.lean` proves
  `BinaryNatLists.readFrame_eq_some_iff` by reconstructing the unary header
  and the declared payload. `canonicalPayload_iff` proves that the empty
  payload or a final true bit exactly characterizes words reproduced by
  mathlib's natural encoder after decoding. The executable
  `decodeCanonicalNatPrefix` returns the decoded value and untouched suffix.
  Its `_eq_some_iff` theorem identifies the consumed prefix with `encodeNat n`,
  its `_eq_none_iff` theorem rules out every such prefix on failure, and
  `_rest_length_lt` gives strict progress, including for zero. Added root
  and Audit imports, five axiom queries and corresponding README, roadmap
  and theorem-status updates.
- **Comparison and proof experiments.** The Coq sibling's `SourceAdapter.v`
  consumes typed naturals in literals. The pinned library's
  `theories/TM/Code/Decode.v` specifies success of `ContainsEncoding.Rel`
  by decomposition into an encoded prefix and a remainder, and failure by
  exclusion of all such decompositions. Read it at
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8` in a separate read-only
  checkout. In Lean, induction on the low bits ending in `[true]` proves
  reconstruction through `decodePosNum`. For the completeness proof,
  unrestricted simplification rewrote `getLastD` before the local validity
  lemma could fire. Excluding that rewrite closes the goal. Lean also
  reserves `prefix` as a keyword, so the induction variable is `lowBits`.
- **Verification.** Targeted build passed 1,268 jobs with no warning from the
  new module. Full `lake build` passed 2,516 jobs. All 1,011 axiom queries
  matched their reports. Twelve are axiom-free and all others use only
  `propext`, `Classical.choice` and `Quot.sound`. The 176-file source scan
  found only the historical `proof_wanted` comment at `PolytimeReduction.lean:43`.
  Twelve executable guards passed. They include the previously accepted false
  final bit, absent separators, truncated payloads, empty and repeated frames,
  and the value 65,537. All 1,023 bitstreams through length nine agreed with
  independent enumeration of canonical encodings and suffixes. Pins and
  tracked dependency sources passed again. Evidence is in `/tmp/np30-full.log`,
  `/tmp/np30-examples.lean` and `/tmp/np30-verified.json`.
- **Ending state and next target.** The verified increment is on tracking
  main for ordinary commit and push. Shared run memory records the resulting
  commit and live comparison. Next lift the strict prefix specification to a
  counted list of naturals. Each frame consumes at least one bit, so reject a
  count larger than the number of remaining bits before iterating. This gives
  a raw-input boundary for clause parsing even when a short header names a
  very large count. Whole-formula recognition and TM2 runtime remain open.

## 2026-11-30 UTC — strict decoding of counted natural lists

- **Start and readiness.** Fetched `solresol/lean-np-hardness`. The clean
  generated `work` branch at `d57008f626cbce7c95df8ad093539867847c3989`
  was ten commits behind main, with none ahead. Preserved it and established
  tracking main at `9f5383c11e946ca7023d0c29ac09ffa2b0873bf5`. There was
  one worktree and no other local research build. Shared run memory was
  absent, so the fetched journal supplied the previous result and next target.
  Verified the published START/runner hashes and sourced runtime env.sh.
  Toolchain, manifest and Lake options matched both commits. Installed the
  nine pinned dependencies in this target's own .lake, verified their origins,
  HEADs and clean tracked sources, restored 2,325 cached files and checked
  all nine direct mathlib imports. The published guard enforced two Lean
  threads, 2 GiB disk reserve, 12 GiB process-group RSS and 30 minutes per
  command under Lean 4.35.0.
- **Result.** `CanonicalNatList.lean` adds a reusable counted body reader.
  For a positive count it probes the bit at index `count - 1` before
  decoding any entries. A zero count accepts immediately. For a reader
  that recognizes exactly its nonempty canonical encodings,
  `decodeCountedBody_eq_some_iff` identifies the entry count, the whole
  consumed word and the suffix. A reverse accumulator preserves order and
  repetitions. `decodeCanonicalNatListPrefix_eq_some_iff` composes this with
  the strict header and natural frame reader. Its rejection and progress
  theorems cover arbitrary bits, including empty lists. Updated the root
  module, Audit, README, roadmap and theorem status.
- **Comparison and experiments.** The Coq sibling's `SourceAdapter.v` counts
  occurrences in typed clauses. At its pinned complexity-library revision
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8`, `TM/Code/DecodeList.v`
  lifts prefix injectivity from elements to tagged lists. The Lean proof
  handles the project's binary length header and its exact suffix.
  The general loop's soundness proof needs `include spec` so Lean retains
  the element reader's contract. Rewriting the count test before simplifying
  avoids normalizing the size bound away from its hypothesis. The first
  implementation scanned the full suffix for its length. An indexed probe
  checks the same condition without that scan, as proved by `countFits_iff`.
- **Verification.** Final targeted build passed 1,269 jobs with no warning
  in the new module. Full `lake build` passed 2,517 jobs. All 1,016 axiom
  queries matched their reports, including 12 axiom-free results. The five new
  reports use only standard axioms, as detailed in theorem status. Scanned
  all 177 project Lean/config files. The only match was the historical
  `proof_wanted` comment at `PolytimeReduction.lean:43`. Fourteen executable
  guards passed. All 8,191 bitstreams through length 12 agreed with permissive
  decoding followed by exact re-encoding. Other cases exercised an oversized
  count of 2^128, malformed headers and entries, truncated frames, repeated
  values, 4,096 zero frames and a 4,096-bit suffix after an empty list.
  Final pin/source checks passed. Evidence is in `/tmp/np1130-final-full.log`,
  `/tmp/np1130-examples.lean` and `/tmp/np1130-verified.json`.
- **Ending state and next target.** The verified increment is ready for an
  ordinary commit and push on tracking main. Shared run memory records the
  resulting hash and live comparison. Next instantiate the counted body
  theorem with the strict list reader and `encodeNatList` for the outer
  clause count. Every list encoding has a nonempty count header. Require an
  empty suffix at the whole-formula boundary, then show the parity conversion
  on packed literals re-encodes every natural. The TM2 time bound remains open.

## 2026-12-01 UTC (2 December Sydney) — exact recognition of binary CNF words

- **Start.** The clean generated `work` branch and fetched `origin/main`
  both pointed to `d506eda638e616b664011577bfd3756c354fd5b1` in
  `solresol/lean-np-hardness`. Preserved `work` and created tracking
  `main` at that commit. The checkout had one worktree, no local research
  build and no previous run memory. The fetched journal supplied the
  counted-clause result and the next experiment.
- **Readiness.** Verified the deployed START and guard, sourced runtime
  env.sh, matched the toolchain, manifest and Lake options to both refs,
  and checked the nine pinned dependencies in the target's fresh .lake.
  All nine origins, exact HEADs and tracked sources matched. The shared
  archive cache supplied all 2,325 files for the nine direct mathlib imports.
  The import smoke test passed with Lean 4.35.0 (`eb6cafb7290e`) and Lake
  5.0.0-src+eb6cafb. Builds used the published two-thread, 2 GiB reserve,
  12 GiB process-group RSS and 30-minute command limits.
- **Result.** `CanonicalNatList.lean` factors the canonical count header
  and body into `decodeCountedPrefix_eq_some_iff`. The existing natural
  list interface and the new `decodeCanonicalListsPrefix_eq_some_iff`
  specialize that result at the two nesting depths. In `CanonicalCNF.lean`,
  `Literal.toNat_ofNat` and `Formula.toNatLists_ofNatLists` reconstruct all
  packed naturals. `Formula.decodeCanonical_eq_some_iff` requires an empty
  suffix and identifies the input with the exact encoding of the returned
  formula. `decodeCanonical_eq_none_iff` characterizes rejection on all bit
  strings. Updated the root imports, audit, README, roadmap and theorem status.
- **Comparison and proof experiment.** The Coq sibling's `SourceAdapter.v`
  preserves literal occurrences in nested typed lists. At the complexity
  library pin `14b5f413d2fb7adecde79c5451b483f9a1af59a8`, `NP/SAT/SAT.v`
  represents polarity separately from the variable. `TM/Code/DecodeList.v`
  lifts prefix injectivity through a list encoding. The Lean proof uses
  the project's binary counts and the even/odd representation. An initial
  polymorphic count reader used monadic bind, which forced its arbitrary
  entry type into the natural header's universe. Matching on the header
  directly keeps the reader universe-polymorphic.
- **Verification.** Targeted build passed 1,297 jobs without a warning in
  either changed proof module. Full `lake build` passed 2,518 jobs. All 1,022
  axiom reports matched their queries. Twelve were axiom-free, and the rest
  used only `propext`, `Classical.choice` or `Quot.sound`. The scan of 178
  project Lean/config files found only the existing `proof_wanted` comment at
  `PolytimeReduction.lean:43`. Twelve executable guards passed. All 131,071
  bitstrings of length at most 16 agreed with permissive decoding filtered by
  exact re-encoding. Additional cases exercised malformed outer, inner and
  literal frames, trailing and truncated words, outer and inner counts of
  2^128, empty clauses and repeated sparse literals. The full log, examples
  and audit report are in `/tmp/np1202-{full.log,examples.lean,verified.json}`.
- **Ending state and next target.** The verified increment is on tracking
  main, with the generated branch retained at the start. The shared run
  memory records the resulting commit and live remote comparison. For the
  next TM2 target, inspect `FrameExtraction.program`: an exhausted input
  can halt in the same control state as success, and `whole_frame` assumes a
  complete frame. Give a one-frame recognizer explicit accept/reject exits,
  check the final payload bit, and bound the run on malformed inputs too.

## 2026-12-02 UTC — linear-time TM2 recognition of one raw natural frame

- **Start and readiness.** The sole checkout of `solresol/lean-np-hardness`
  was clean on generated `work` at `d57008f626cbce7c95df8ad093539867847c3989`.
  It was twelve commits behind fetched `main` with none ahead. Preserved
  `work` and established tracking `main` at
  `c6e3099747218fc3649ea6e2cecaa8dd4b555da4`. No competing local research
  build was present. The snapshot had no run memory, so this journal supplied
  continuity. Verified the published START and runner, sourced runtime
  env.sh, and matched the toolchain, manifest and Lake options to both refs.
  Installed nine exact pinned Git revisions in the target's own .lake.
  Verified origins and tracked sources. The cache restored 2,325 local
  archives and the nine-import smoke test passed under Lean 4.35.0
  (`eb6cafb7290e`) and Lake 5.0.0-src+eb6cafb. The published runner used two
  Lean threads, 2 GiB disk reserve, 12 GiB process-group RSS and 30 minutes
  per command.
- **Checked result.** `CanonicalNatFrameMachine.lean` adds a three-stack
  finite TM2 routine. `CanonicalNatFrame.raw_exits` identifies its Boolean
  verdict with strict prefix decoding on every raw input. It consumes a
  complete frame and leaves its exact suffix, including when the final
  payload bit is invalid. An incomplete frame leaves empty input. Both exits
  clear all marks and preserve the caller's output below the verdict.
  For `h` leading ones, the cost is exactly `2h + 2` transitions, even on
  truncated input. `steps_le` bounds this by `2N + 2` in original raw bits.
  `frame_exits` and `natural_exits` specialize the result to complete frames
  and canonical naturals. Added root and Audit imports and updated README,
  ROADMAP and THEOREM_STATUS.
- **Comparison and proof experiments.** The Coq sibling's SourceAdapter
  works on typed naturals and CompilerComplexity separates its size and
  time results. In the separate read-only checkout of its complexity library
  at `14b5f413d2fb7adecde79c5451b483f9a1af59a8`, `TM/Code/Decode.v`'s
  `ContainsEncoding.Rel` distinguishes a matching prefix and suffix from the
  absence of any matching prefix. The Lean machine uses the project's own
  binary frame and counted TM2 transitions. On EOF the payload loop records
  false and spends the remaining marks in the same loop. This yields one
  cost formula for valid words, missing separators and short payloads.
  In the first proof attempt unrestricted simplification obscured
  `List.getLastD_cons`, and a second unconstrained iterate rewrite split
  the payload duration. Excluding `List.getLastD_eq_getLast?` and instantiating
  `Function.iterate_add_apply step 1 n` isolate the last-bit and header
  steps. Definitional reduction handles the empty-input case.
- **Verification.** Final targeted build passed 1,270 jobs with no warning in
  the new module. Full `lake build` passed 2,519 jobs. All 1,026 axiom
  reports matched the queries. Twelve were axiom-free. The three execution
  theorems use `propext`, `Classical.choice` and `Quot.sound`; the numeric
  bound uses `propext` and `Quot.sound`. The 179-file unfinished-proof scan
  found only the existing explanatory comment at `PolytimeReduction.lean:43`.
  Ten executable guards passed. Nine cover concrete runs including empty
  input, zero, invalid final bits with trailing data, an unterminated
  100-bit header and a truncated 64-bit payload. The tenth ran the actual
  machine on all 8,191 bitstrings through length 12, comparing its verdict
  with permissive decoding and exact re-encoding, and checking elapsed
  steps, remaining input, an empty counter and a preserved output suffix.
  Pins and tracked dependency sources passed again. Evidence is in
  `/tmp/np1202-full.log`, `/tmp/np1202-verification.json` and
  `/tmp/np1202-checks.lean`.
- **Ending state and next experiment.** The verified increment is on tracking
  main for an ordinary commit and push. The live branch still matched the
  starting commit just before committing. Shared run memory records the
  resulting hash and remote comparison after push. For counted-list
  recognition, retain a validated header's payload on a separate stack and
  implement the bound from `decodeCountedBody_of_length_lt` before expanding
  or looping over the count. That bound matters on a short word whose binary
  header represents an exponentially larger natural.

## 2026-12-03 UTC (4 December Sydney) — retain a validated binary count header

- **Start.** Fetched `solresol/lean-np-hardness` at
  `978832f4e17801b1df52d70c3ecb8100b37ff22a`. Generated `work` was
  clean at `d57008f`, thirteen commits behind with none ahead. Preserved it
  and established tracking `main` at the live commit. There was one local
  worktree and no competing build. The other live branch's last change
  was an October README edit. The published snapshot had no run memory.
  Created it and used the fetched journal for continuity.
- **Readiness.** Verified the deployed START and runner, sourced runtime
  env.sh and checked the target's toolchain, manifest and Lake options
  against the starting commit. All nine dependency URLs and revisions
  matched the shared archive receipt. The public mathlib Git URL with
  the `.git` suffix requested credentials. Fetching the same pinned object
  from the suffixless GitHub URL succeeded. Each package has the manifest
  origin, exact HEAD and clean tracked sources in this checkout's own
  .lake. Reused 2,325 cached files and checked all nine direct mathlib
  imports with Lean 4.35.0 (`eb6cafb7290e`) and Lake 5.0.0-src+eb6cafb.
  Builds used two Lean threads, a 2 GiB disk reserve, a 12 GiB process-group
  RSS limit and 30 minutes per command.
- **Result.** `CountHeader.readBits_prefix_exits` generalizes the existing
  loader to missing separators and short payloads. It identifies the high
  zero padding on truncation and recovers the previous complete-frame
  contract. `CanonicalCountHeaderMachine.lean` uses that same loader and
  records whether the initial input was empty. A final top-bit test retains
  the valid count in most-significant-first order or clears all tentative
  digits. `raw_exits` proves agreement with strict decoding on every raw
  word, the exact unread suffix of complete frames, and preservation of
  output below the verdict. For `h` leading ones, acceptance takes exactly
  `2h + 4` steps and rejection takes `3h + 5`. `steps_le` bounds both
  by `3N + 5` for `N` raw bits. `frame_exits` and `natural_exits` give
  the component contracts. Moved two shared header lemmas to
  `CanonicalNatFrame.lean` for both machines. Updated root imports, Audit,
  README, roadmap and theorem status.
- **Comparison and proof experiments.** The Coq sibling's
  `CompilerComplexity.v` bounds typed clause and formula lengths by their
  encoded sizes. At its exact complexity-library pin
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8`, `TM/Code/Decode.v`
  relates a successful parse to the consumed prefix and the remaining tape.
  Consulted a separate read-only checkout. Lean checks its own framing and
  transition counts. Repeated rewriting of a positive padding length as its
  predecessor plus one recursed inside the new subtraction. A single rewrite
  proves that the tentative top bit is false. Simplifying the complete-frame
  equality handles the dependent Boolean decision in the time expression.
- **Verification.** The targeted build passed 1,455 jobs with no warnings in
  the changed modules. Full `lake build` passed 2,520 jobs. All 1,033 audit
  queries matched their reports, including 12 axiom-free declarations. All
  seven added reports use only the standard axioms recorded in theorem status.
  Scanned 180 project Lean/config files. The sole match was the existing
  explanatory `proof_wanted` comment at `PolytimeReduction.lean:43`. Nine
  executable guards passed. One checked the concrete machine on all 8,191
  bitstrings of length at most 12 against re-encoding of the permissively
  read payload. It also checked the exact halt step, both work stacks, unread
  input and output suffix. Other cases covered an unterminated header,
  truncation, a complete invalid payload above a suffix, a 257-bit count
  payload, and zero above 4,096 unread bits. Pins and dependency checks
  passed again. Evidence is in `/tmp/np1204-full.log`,
  `/tmp/np1204-examples.lean` and `/tmp/np1204-verified.json`.
- **Ending state and next target.** The verified increment is ready for an
  ordinary commit and push on tracking main. Shared run memory records
  the resulting commit and live comparison. Next implement the size test
  before unary expansion. One route is to copy a mark per remaining body
  bit, convert that bounded length to binary, and compare it with the
  retained count while preserving the unread body. Charge the copies,
  digit orientation and cleanup even when the count exceeds the body length.

## 2026-12-04 UTC (5 December Sydney) — bound the binary count by the unread body

- **Start and readiness.** The clean generated `work` branch and live
  `solresol/lean-np-hardness` main both pointed to
  `ab51b194a4a5f5f1da1eab687a5092600f7a3c49`. Preserved `work` and
  established tracking `main` there. The sole worktree had no competing
  research build. The other live branch ends at an October README edit.
  Created the absent run memory and read the fetched journal. Verified the
  saved START deployment and unchanged toolchain, manifest and Lake options.
  Installed the nine exact manifest revisions in this checkout’s fresh
  `.lake`, verified their origins and clean tracked sources, restored 2,325
  local mathlib archives and checked all nine direct mathlib imports.
  Guarded commands used Lean 4.35.0 at `eb6cafb7290e`, two threads, a 2 GiB
  disk reserve, a 12 GiB process-group RSS limit and 30 minutes per command.
- **Result.** `CanonicalNatList.lean` exposes the pure bounded-header success
  contract `decodeBoundedCountPrefix_eq_some_iff`. In `CountFitsMachine.lean`,
  `CountFits.checkBody_exits` decrements a private binary copy once per body
  bit. The remaining number is the truncated difference between the count and
  the body length. Each loop step restores one bit of the original body.
  `raw_exits` includes strict header parsing and rejection cleanup. It keeps
  the original count digits only on success and preserves caller output below
  the verdict. `steps_le` gives `N * (6N + 22) + 16` in complete raw bits.
  Updated root imports, Audit, README, roadmap and theorem status.
- **Comparison and proof experiments.** The sibling’s `CompilerComplexity.v`
  bounds typed list lengths by encoding size. Its complexity-library pin
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8` bounds binary comparison by
  digit lengths in `L/Functions/BinNumsCompare.v`. Consulted that source in
  a separate read-only checkout. The Lean machine uses the existing saturated
  predecessor through `ofMachine_extended_exits`; it never expands the
  declared count to unary. An initial induction left natural predecessor
  opaque to arithmetic. Rewriting `Nat.pred_eq_sub_one` and `Nat.sub_sub`
  closed the residual invariant. The test interpreter needed explicit
  `List Bool` types for equality on the dependent stack projections.
- **Verification.** Targeted build passed 1,459 jobs with no changed-module
  warnings. Full `lake build` passed 2,521 jobs. All 1,037 axiom queries
  matched their reports, including 12 axiom-free declarations. The four
  new audits use only the standard axioms listed in theorem status. The
  181-file source/config scan found only the existing explanatory
  `proof_wanted` comment at `PolytimeReduction.lean:43`. Eleven executable
  guards passed. They ran the TM2 on all 8,191 words through length 12,
  boundary counts 5, 6 and 7 above six bits, zero above 1,024 bits and
  a count of 2^128 above three bits. The oracle used permissive framing
  and exact digit re-encoding, checking the deadline and all seven stacks.
  Evidence is in `/tmp/np1205-{full.log,examples.lean,verified.json}`.
- **Ending state and next experiment.** Verified on tracking main. The live
  branch still matched the starting commit before committing. Shared run
  memory records the resulting hash and push status. Next apply
  `CountHeader.hornLoop_exits` only on the accepted branch, where the numeric
  count is bounded by body bits. Use the resulting counter to drive
  `CanonicalNatFrame.raw_exits` exactly once per requested entry, stopping
  and clearing remaining marks on the first malformed frame.

## 2026-12-05 UTC (6 December Sydney) — validate the counted entries on raw input

- **Start and readiness.** The clean generated `work` branch and live
  `solresol/lean-np-hardness` main agreed at
  `ecf466d9b59bfddc3f204642b3179b8b8aa36925`. Preserved `work` and
  established tracking `main` at that commit. There was one worktree and
  no active Lean build. Run memory was absent in the published snapshot.
  Created it and used the fetched journal for continuity. Checked the
  saved START deployment and sourced the published runtime. Verified the
  toolchain, Lake options and manifest against the starting commit. All
  nine dependency URL/revision pairs matched the shared archive receipt.
  Installed those exact revisions into the target's own `.lake`, checked
  origins and clean tracked sources, reused 2,325 cached files and checked
  the nine direct Mathlib imports. Lean 4.35.0 (`eb6cafb7290e`) and Lake
  5.0.0-src+eb6cafb ran with two threads, a 2 GiB disk reserve, a 12 GiB
  process-group RSS limit and a 30-minute command limit.
- **Result.** `CountedNatEntriesMachine.lean` places the single-frame
  recognizer on the count loader's stacks. A valid entry consumes one
  mark. On the first malformed frame the machine keeps its unread suffix,
  drains every mark and returns false above the caller's output.
  `CountedNatEntries.raw_exits` gives a bound of `2B + 7n + 4` for
  `B` body bits and `n` preloaded marks. `fromDigits_exits` includes Horner
  expansion under `n ≤ B`. `CanonicalNatListMachine.lean` wires this stage
  to the success branch of `CountFits.routine` on the same seven stacks.
  `CanonicalNatList.raw_exits` covers all raw words within
  `N * (11N + 37) + 22` steps. `inspect_eq_decode` gives agreement with
  the strict list decoder and its successful suffix. Added
  `decodeCanonicalNatListPrefix_eq_bounded` to the pure decoder and updated
  root imports, Audit, README, roadmap and theorem status.
- **Comparison and proof experiments.** The Coq sibling's
  `CompilerComplexity.v` bounds clause and formula lengths by encoded size.
  In a separate comparison checkout at its complexity-library pin
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8`, `TM/Code/DecodeList.v`
  checks an element and continues only on success. The Lean loop uses an
  independent remaining-entry counter. Its successful-iteration bound
  charges the width to the consumed frame by splitting off the exact tail.
  An initial additive constant missed one transition on an empty word with
  one outstanding mark. Counting the drain's final test and the outer
  loop exit gives the bound above. Stack-map writes needed the explicit
  identity `List.map_id` after case analysis on the source and target slots.
- **Verification.** Targeted build passed 1,463 jobs. Full `lake build`
  passed 2,523 jobs with no warnings in the changed parsing modules. All
  1,045 axiom reports matched their queries, including 12 axiom-free
  results. All eight new reports use only the standard axioms recorded
  in theorem status. The 183-file scan found only the existing explanatory
  `proof_wanted` comment at `PolytimeReduction.lean:43`. Twelve executable
  guards passed. The full TM2 ran on all 8,191 words through length 12
  against a separate parser that splits by width and re-encodes each value.
  Tests checked the polynomial deadline, all seven stacks, and the suffix
  on rejection. Additional cases included repeats, a bad entry after a good
  one, 256 requested entries with a bad first frame, and a count of 2^128
  above three bits. A separate test ran the preloaded loop on 1,275
  count/word pairs and checked all five stacks. Evidence is in
  `/tmp/np1206-{full.log,examples.lean,verified.json}`.
- **Ending state and next target.** Verified on tracking main. The live
  branch still matched the starting commit before committing. Shared run
  memory records the resulting hash and push state. Next use the list
  recognizer as the inner row check for `decodeCanonicalListsPrefix`.
  Keep the outer count on a separate retained stack, clear it on the first
  bad row, and charge the quadratic inner bound for each attempted row.

## 2026-12-06 UTC (7 December Sydney) — recognize counted rows of canonical natural lists

- **Start and readiness.** The generated `work` branch was clean at
  `d57008f626cbce7c95df8ad093539867847c3989`, one worktree, with no active
  Lean build. Fetched `solresol/lean-np-hardness`, checked ancestry and
  fast-forwarded 16 commits to `de245edf81c709af336b0dda7c463f876c4828a3`
  on `origin/main`. Preserved `work` and set its upstream there. The
  shared run memory was absent in the snapshot, so the fetched journal
  supplied continuity. Verified the published START deployment, Lean
  4.35.0 at `eb6cafb7290e`, Lake 5.0.0-src+eb6cafb, and unchanged hashes
  for the toolchain, Lake options and manifest. Installed the nine exact
  dependency revisions into the target's own `.lake`, verified origins and
  clean tracked sources, reused 2,325 cached archives and checked all nine
  direct Mathlib imports. The published guard enforced two Lean threads,
  2 GiB disk reserve, 12 GiB process-group RSS and 30 minutes per command.
- **Result.** `CanonicalRowBodyMachine.lean` extends the seven-stack row
  recognizer with an independent outer counter. Each accepting iteration
  pops one mark and validates one row. A false verdict clears the remaining
  marks and preserves both the failing row's unread suffix and the caller's
  output. `inspect_eq_true_iff` characterizes success as exactly the
  concatenation of the requested rows in source order. `inspect_eq_decode`
  agrees with `decodeCountedBody decodeCanonicalNatListPrefix`.
  `raw_exits` bounds the entire loop by `n * (B * (11B + 37) + 25) + 6`
  for `n` preloaded rows and `B` raw body bits. `bounded_exits` gives the
  body-only cubic bound under `n ≤ B`. Updated the root imports, Audit,
  README, roadmap and theorem status.
- **Comparison and proof experiments.** The Coq sibling separates clause
  and formula sizes in `CompilerComplexity.v`. At its complexity-library
  pin `14b5f413d2fb7adecde79c5451b483f9a1af59a8`, consulted
  `theories/TM/Code/DecodeList.v` in a separate read-only checkout. Its
  element verdict controls whether the outer loop continues. In Lean,
  dispatching on the previous verdict also handles a bad last row without
  a second row call. `extend_exits` preserves the independent row marks.
  Type inference through two stack sums initially left the output alphabet
  and dispatch cost unresolved. Supplying the Boolean instances, alphabet
  and starting stacks made the dispatch proof check. The test interpreter
  uses Boolean-list equality for its dependent stack projections.
- **Verification.** Targeted build passed 1,464 jobs, full `lake build`
  passed 2,524. All 1,049 axiom reports matched the queries, with 12
  axiom-free. All four new reports use only `propext`, `Classical.choice`
  and `Quot.sound`. The 184-file scan found only the existing explanatory
  `proof_wanted` comment at `PolytimeReduction.lean:43`. Ten executable
  guards checked the concrete TM2 against an independent width-splitting,
  re-encoding parser, including every word through nine bits with each
  count from zero through four (5,115 pairs). Nine further cases covered
  empty and repeated rows, a bad second row with a retained suffix, early
  failure with 256 marks, and an inner count of 2^128. Checks compared
  all eight stacks at exit within the proved deadline. Evidence is in
  `/tmp/np1207-{guards.lean,full.log,verified.json}`.
- **Ending state and next target.** Verified on `work` tracking `main`.
  Run memory records the resulting commit and live push check. Next extend
  `CountFits.routine` over the eighth stack at the outer header. On success,
  wire the retained digits and scratch to `CountHeader.hornLoop_exits` with
  its accumulator at the outer counter, then call `CanonicalRowBody.routine`.
  Charge expansion only under the checked count-fit bound. At the complete
  CNF boundary, also check that the returned suffix is empty.

## 2026-12-07 UTC (8 December Sydney) — recognize whole binary CNF words on a finite TM2

- **Starting point.** The saved workspace had one clean worktree, on generated
  `work` at `d57008f626cbce7c95df8ad093539867847c3989`. No concurrent
  local Lean build was running. Fetched `solresol/lean-np-hardness` and
  verified the snapshot was 17 commits behind its direct descendant,
  `aa8a11fc71950b6bb2f0f8713c0c78082719d2c4`. Kept `work` at the snapshot
  and created local `main` at the research tip, tracking `origin/main`. Shared memory was absent, so the fetched journal supplied continuity.
- **Readiness.** Verified the deployed START and runtime guard, sourced the
  shared environment, and matched the toolchain, manifest and Lake options
  to the research tip. Lean 4.35.0 (`eb6cafb7290e`), Lake 5.0.0-src+eb6cafb
  and elan 4.2.4 passed. Installed the nine exact manifest revisions into
  this target's own `.lake`, checked each origin and clean tracked sources,
  reused 2,325 archives and checked all nine direct Mathlib imports. The
  published guard enforced two Lean threads, a 2 GiB disk reserve, 12 GiB
  process-group RSS and 30 minutes per command.
- **Result.** In `CanonicalCNFMachine.lean`, `prefix_exits` connects the
  outer `CountFits` guard, Horner expansion on the eighth stack and the
  row checker. Only a count bounded by the unread body reaches expansion.
  `inspect_eq_decode` agrees with the strict nested-list prefix decoder,
  including its successful suffix. `CanonicalNatList.lean` now factors
  the guard via `decodeCountedPrefix_eq_bounded` for any entry reader.
  One final TM2 step checks the previous verdict and input exhaustion.
  `raw_exits` gives a bound of `N * (N * (11N + 48) + 53) + 25` on all
  raw words of length `N`, retaining the unread tail and caller output.
  `accepts_iff` identifies success with exactly the image of the formula
  encoder. Added the imports, five audits, and documentation in the README,
  roadmap and theorem status.
- **Comparison and proof experiments.** The Coq sibling's `SourceAdapter.v`
  preserves typed clause occurrences and `CompilerComplexity.v` bounds
  counts by encoding size. Read the exact complexity library at
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8` in a separate read-only
  checkout. `TM/Code/DecodeList.v` uses an element check inside a list
  loop, and `CheckTapeContains.M` in `Decode.v` performs its own end check
  after the prefix machine. Lean uses a peek for the empty raw suffix.
  Unfolding the entire stack layout in that final step left the guard's
  private representation opaque. Two projection lemmas and the output-update
  equation proved it without opening the guard's internals.
- **Verification.** The final targeted build passed 1,466 jobs without
  warnings in the changed modules. Full `lake build` passed 2,525 jobs.
  All 1,054 axiom reports matched their queries and used only standard
  axioms, with 12 axiom-free. The source scan of 185 Lean files found only
  the existing explanatory `proof_wanted` comment at
  `PolytimeReduction.lean:43`. Nine executable guards ran the actual
  prefix and complete-word routines against an independent parser that
  splits each frame by width and re-encodes the numeric value. They
  checked all eight stacks and the proved deadlines on all 8,191 words
  through 12 bits and eight further cases, including repeated rows,
  trailing zero and one, noncanonical or truncated inner data, 256
  requested rows, and outer and inner counts of 2^128. The test interpreter
  uses a typed Boolean-list equality for the dependent stack projections.
  Checked pins and dependency sources again. Evidence is in
  `/tmp/np1208-{target.log,full.log,guards.lean,verified.json}`.
- **Ending state.** Verified on tracking `main`. The live branch still
  matched the starting commit before committing. Shared run memory records
  the resulting commit and live push comparison.
- **Next experiment.** Prove the returned tail has length at most the input
  length on both verdicts, including the first bad frame inside a row.
  Drain that tail after computing the Boolean verdict and charge its steps
  in the original input length. This supplies the empty input stack needed
  for standalone `TM2OutputsInTime` and polynomial-time packaging on
  `RawBoolList.finEncoding`.

## 2026-12-08 UTC (9 December Sydney) — standalone Boolean decider for binary CNF words

- **Start and readiness.** The single clean worktree in `solresol/lean-np-hardness`
  was on generated `work` at `814d4f936a82985b1f15c787c7d91e2077bde26f`,
  identical to fetched and live `main`. Preserved `work` and established
  tracking `main`. The other live branch ends with October README and
  licence commits. No concurrent local Lean build was running. Run memory
  was absent in this snapshot, so the fetched journal supplied continuity.
  Verified the shared Start deployment, the three project configuration file
  hashes, Lean 4.35.0 (`eb6cafb7290e`), Lake 5.0.0-src+eb6cafb and elan
  4.2.4. Restored the nine exact dependencies into this checkout, checked
  their origins and clean tracked sources, and loaded all nine direct
  mathlib imports from 2,325 cached archives. Ran builds with the published
  two-thread, 2 GiB disk reserve, 12 GiB group RSS and 30-minute guard.
- **Proof and machine.** In `CanonicalCNFDecider.lean`, `inspect_suffix`
  proves that even a bad header or a rejected literal in a later row leaves
  a suffix of the original word. The same bounded-header lemma applies at
  the row and formula boundaries. `cleanup_exits` preserves the output and
  drains the suffix in exactly `2L + 1` steps. After the full-word verdict
  has been recorded, `outputsInTime` gives canonical halt with only that
  bit and bound `N * (N * (11N + 48) + 55) + 26` in original input bits.
  `computableInPolyTime` uses the identity word encoding and singleton
  Boolean encoding. `language_inP` applies this witness and the existing
  `accepts_iff` to the image of the formula encoder. Updated the root and
  audit imports, README, roadmap and theorem status.
- **Comparison and proof experiment.** The Coq sibling's `SourceAdapter.v`
  uses lists of clause occurrences and `CompilerComplexity.v` bounds their
  sizes separately. Read `theories/TM/Code/Decode.v` at its complexity
  library pin `14b5f413d2fb7adecde79c5451b483f9a1af59a8` in an independent
  read-only checkout. `CheckTapeContains.Terminates` charges the final tape
  traversal to the original right-tape length. The Lean proof uses
  `List.IsSuffix.trans` at each nested return and `IsSuffix.length_le`
  once at the final drain. Bundling the machine initially failed to infer
  finiteness of the inner stack index through `binaryPredComputer.K`.
  Installing its existing `kFin` field as a local instance solved the
  packaging obligation.
- **Verification.** Targeted build passed 1,467 jobs with no warning in the
  new module. Full `lake build` passed 2,526 jobs. All 1,059 axiom reports
  matched their queries, including 12 axiom-free reports. Each of the five
  new audits uses only `propext`, `Classical.choice` and `Quot.sound`.
  The 186-file Lean/config scan found only the explanatory `proof_wanted`
  comment at `PolytimeReduction.lean:43`. Executed the bundled machine on all
  4,095 words through 11 bits and 12 targeted cases, checking all eight stacks
  at halt against an independent width-splitting, re-encoding parser within
  the claimed deadline. Cases cover repeated rows and literals, a truncated
  literal, trailing bits, a noncanonical second literal with 64 unread bits,
  and oversized outer and inner counts of `2^128`. Rechecked pins,
  dependency origins and clean tracked sources. Evidence is in
  `/tmp/np1209-{guards.lean,full.log,verified.json}`.
- **Ending state and next experiment.** Verified on tracking `main`.
  Live main still matched the starting revision before commit. Run memory
  records the resulting commit and push comparison. No proof blocker remains
  for this checker. Next give a raw-to-typed adapter the semantics
  `(CNF.Formula.decodeCanonical word).getD [[]]`. Prove valid encodings
  pass through, malformed words map to an unsatisfiable formula, and then
  charge preserving the original bits during the Boolean check.

## 2026-12-09 UTC (10 December Sydney) — convert arbitrary bit strings to typed binary CNF

- **Start and readiness.** Live `main` in `solresol/lean-np-hardness` was
  `923974bca82b0eec418cba527e1551b6ac7aa571`. The single clean worktree
  started on generated `work`, 19 commits behind at `d57008f`. Preserved
  that branch and established tracking `main` at its verified descendant.
  The other remote branch ends with an October README change. No concurrent
  local build was running. Created absent run memory and used the fetched
  journal for continuity. Verified the saved Start deployment, toolchain,
  manifest and Lake options, elan 4.2.4, Lean 4.35.0 (`eb6cafb7290e`), and
  Lake 5.0.0-src+eb6cafb. Installed the nine pinned dependency revisions
  into the target's own `.lake`, verified their origins and clean tracked
  sources, restored 2,325 cached archives, and checked all nine direct
  mathlib imports. The published build guard enforced two Lean threads,
  2 GiB disk reserve, 12 GiB group RSS and 30 minutes per command.
- **Increment.** `MachineAdapters.RawCNF.toFormula` uses the strict decoder
  with default `[[]]`. `toFormula_encode`, `toFormula_of_malformed`,
  `not_satisfiable_of_malformed` and `satisfiable_iff` give the typed
  semantics. `encode_toFormula` identifies the bit string on either verdict.
  Exposed `CanonicalRowBody.set_out` and generalized the decider's cleanup
  proof to `CanonicalCNF.standalone_exits` with an arbitrary output suffix.
  The adapter copies the input to output in exactly `4N + 2` steps, using
  the initially empty row counter as scratch. The checker leaves its verdict
  above the saved word. Dispatch pops that bit, keeps the saved word on true,
  or drains it and emits the constant on false. `outputsInTime` and
  `computableInPolyTime` bound the full eight-stack TM2 by
  `N * (N * (11N + 48) + 61) + 31` in raw input bits.
- **Design and proof experiment.** In the Coq sibling, `CompilerSyntax.v`
  branches to a fixed rejecting instance and `CompilerComplexity.v` bounds
  its size separately. Read `theories/NP/SAT/SAT.v` at the pinned library
  revision `14b5f413d2fb7adecde79c5451b483f9a1af59a8` in a separate
  read-only checkout. Its empty disjunction evaluates to false and its empty
  conjunction to true. Lean uses its own empty-clause lemma and TM2 proof.
  Reconstructing an output update with `change` left a dependent list
  append ambiguous. Rewriting the two concrete stack projections in the
  existing routine theorem avoided reconstructing the append.
- **Verification.** Imported the module in the root and Audit. Updated the
  README, roadmap and theorem status. The targeted build passed 1,468 jobs.
  The executable check compared the machine's eight stacks at halt with a
  permissive decoder followed by exact re-encoding. All 4,095 words through
  11 bits and 12 targeted cases passed within the proved deadline. Cases
  include the empty conjunction, the rejecting singleton, repeated rows and
  literals, both trailing bits, truncation, a noncanonical literal followed
  by 64 unread bits, and inner and outer counts of `2^128`. The temporary
  interpreter needs `Turing.initList` for the canonical start configuration.
  Full `lake build` passed 2,527 jobs. All 1,067 axiom reports matched their
  queries, with 12 axiom-free. All eight new reports use only `propext`,
  `Classical.choice` and `Quot.sound`. The 187-file proof scan found only
  the existing explanatory `proof_wanted` comment at `PolytimeReduction.lean:43`.
  Final configuration hashes, dependency origins, exact revisions and
  tracked sources passed. Evidence is in `/tmp/np1210-{target4,full,guards2}.log`
  and `/tmp/np1210-verified.json`.
- **Ending state and next experiment.** Verified on tracking `main`, with
  the starting commit still live before commit. The shared run memory
  records the resulting commit and push comparison. No proof blocker.
  Bundle raw binary SAT and raw exact 3-SAT as languages. Use the adapter
  for the raw-to-typed reductions and the existing bit-preserving identity
  machine for the typed encoder in the reverse direction. The empty-clause
  fallback also rules out malformed yes-instances for every exact width.

## 2026-12-10 UTC (11 December Sydney) — polynomial reductions between raw and typed SAT

- **Start and readiness.** Fetched live `main` at
  `2a84a83ef3792614b399cdc5b79fda4938fb4c58` in `solresol/lean-np-hardness`.
  The clean generated `work` branch was 20 commits behind it. Preserved
  `work` and established tracking `main` at the verified descendant in the
  sole worktree. The other live branch still ended with the October README
  change. No other local Lean build was running. Created absent run memory
  and used the fetched journal for continuity. Verified the saved Start
  deployment and sourced the shared runtime. Toolchain, manifest and Lake
  configuration matched the starting revision. Verified elan 4.2.4, Lean
  4.35.0 (`eb6cafb7290e`) and Lake 5.0.0-src+eb6cafb. Installed the nine
  pinned dependencies only in this target's `.lake`, verified all origins,
  revisions and clean tracked sources, reused 2,325 cached archives and
  checked all nine direct mathlib imports. Builds used the published runner
  with two Lean threads, 2 GiB disk reserve, 12 GiB group RSS and a
  30-minute command limit.
- **Increment.** In `RawCNFReductions.lean`, `wordLanguage` defines
  membership independently of normalization as the image of the typed
  yes-instances under `Formula.encode`. Encoder injectivity gives
  `accepts_encode_iff`. For every fixed width, `exactKSAT_toFormula_iff`
  uses satisfiability of a normalized yes-instance to recover its original
  formula. This covers malformed words and retains the positive-width guard
  and repeated occurrences. `satToTyped` and `exactKToTyped` reuse the
  cubic normalizer. In the opposite direction, `encodeComputableInPolyTime`
  instantiates mathlib's identity machine on the already supplied bits with
  polynomial `1`. It witnesses `satToRaw` and `exactKToRaw`. The two width-three
  specializations transport the exact 3-SAT verifier and hardness theorem.
  `rawSAT_NPComplete` and `rawExactThreeSAT_NPComplete` give both
  classifications over arbitrary bit strings. Updated root and audit
  imports, README, roadmap and theorem status.
- **Comparison and proof experiment.** Read the Coq sibling's
  `SourceAdapter.v` and `CompilerComplexity.v` and the separate read-only
  complexity library checkout at `14b5f413d2fb7adecde79c5451b483f9a1af59a8`.
  Its `kSAT.v` uses the same positive-width guard and counts literal
  occurrences. Lean's bit-level cost and correctness use Lean witnesses.
  The new module built on the first attempt. An auxiliary edge-case check
  initially tried field notation on a list literal, which elaborated as
  `List.encode`. Using `Formula.encode []` and `Formula.encode [[]]` and
  specifying the predicates in those examples resolved the elaboration errors.
- **Verification.** Targeted build passed 1,470 jobs and full `lake build`
  passed 2,528 jobs. All 1,078 axiom queries matched their reports, including
  12 axiom-free declarations. All eleven new audits use only `propext`,
  `Classical.choice` and `Quot.sound`. The 188-file Lean/config scan found
  only the existing explanatory `proof_wanted` comment at
  `PolytimeReduction.lean:43`. Six auxiliary Lean examples checked the
  empty conjunction, width zero, a canonical empty clause, repeated literals,
  a satisfiable width-two clause and a trailing-bit rejection at every width.
  Evidence is in `/tmp/np1211-target.log`, `/tmp/np1211-full.log`,
  `/tmp/np1211-verified.json` and `/tmp/np1211-cases2.log`.
- **Ending state and next experiment.** Verified on tracking `main` with no
  proof blocker. The shared run memory records the commit and remote comparison
  after push. Next compose the explicit raw SAT to raw exact 3-SAT map through
  normalization, dense renaming, the unary `ChainMachine.reduction`, binary
  conversion and final encoding. Identify its output on arbitrary raw inputs
  and carry the composed polynomial bound in their original bit length.

## 2026-12-11 UTC (12 December Sydney) — raw SAT to raw exact 3-SAT in original input bits

- **Start and readiness.** Verified live `solresol/lean-np-hardness` main at
  `6a64bef0cd8980114162c75c92df2599c5094292`. The sole worktree was clean.
  Preserved generated `work` at `d57008f` after checking ancestry and
  established tracking `main`. No concurrent local researcher was evident.
  The fresh snapshot lacked run memory, so this run created it and read
  the fetched journal. Verified the saved Start deployment, sourced the
  published runtime, checked Lean 4.35.0 (`eb6cafb7290e`), Lake
  5.0.0-src+eb6cafb, elan 4.2.4 and all three configuration hashes. Installed
  the nine exact manifest revisions in this checkout's own `.lake`, checked
  their origins and clean tracked sources, and restored 2,325 existing
  archives. All nine direct mathlib imports passed. The published build
  guard used two Lean threads, 2 GiB reserve, 12 GiB group RSS and 30 minutes.
- **Increment.** In `RawSATToThreeSAT.lean`, executable `RawCNF.toExactThree`
  maps a canonical formula to the binary encoding of
  `Chain.chainThree f.denseRename`. Malformed input maps to the chain for
  one empty clause. `toExactThree_spec` identifies the strict decode and
  proves width three, and `toExactThree_correct` proves the independent
  membership equivalence. `typedToExactThreeWordComputableInPolyTime`
  composes dense renaming, unary splitting, binary conversion and encoding.
  The normalized input has at most `N + 4` bits, since its fallback is four
  bits. For original input length `N`, `toExactThreeOutputsInTime` bounds
  the canonical TM2 halt by `T(N + 4) + 4(N + 4) + 4 + D(N)`, where `T` is
  the typed composition polynomial and `D` the cubic normalizer bound.
  `satToExactThree` packages the word map, equivalence and machine.
  Updated root and audit imports, README, roadmap and theorem status.
- **Comparison and proof experiments.** Consulted the sibling's
  `SourceAdapter.v` and `CompilerComplexity.v` and the separate read-only
  complexity checkout at `14b5f413d2fb7adecde79c5451b483f9a1af59a8`.
  Its `kSAT.v` counts literal occurrences and `kSAT_to_SAT.v` uses a fixed
  rejecting instance and charges encoded size. The Lean bit and TM2
  bounds use local proofs. Inferring the final typed composition from its
  expected result unfolded `Formula.encode` too far. Naming the intermediate
  encoding and the component maps fixed elaboration. The outer step uses
  `compositionMachine_outputsInTime` with the actual normalized word.
  Applying polynomial monotonicity at its explicit endpoints and adding the
  transfer inequality avoids an arithmetic tactic treating beta-equivalent
  evaluations as independent. Specifying the concrete machine and original
  word length resolved the remaining alphabet and encoding projections.
- **Verification and ending state.** Targeted build passed 1,516 jobs and
  full `lake build` passed 2,529. All 1,087 axiom reports matched their
  queries. Twelve are axiom-free and all nine new reports use only
  `propext`, `Classical.choice` and `Quot.sound`. Scanned 189 Lean/config
  files. The only match was the existing explanatory `proof_wanted` comment
  at `PolytimeReduction.lean:43`. Executable checks used permissive decode
  plus exact re-encoding, clause lengths and exhaustive assignments on
  occurring variables. All 1,023 bit strings of lengths zero through nine,
  seven targeted formulas and both trailing bits on each passed. Cases
  include empty conjunction and clause, opposite units, repeats and a
  sparse variable numbered `2^128`. Build and audit evidence is in
  `/tmp/np1212-{target4,full,final-build}.log` and
  `/tmp/np1212-verified.json`. Verified increment on tracking `main`.
  Run memory records its commit and live post-push comparison.
- **Next experiment.** Prove the chain emits exactly two tail clauses, three
  more per source clause, and one per literal occurrence. Combine that
  count with bounds on dense and fresh variable indices to give a direct
  bound on the final binary output length in the original raw bits.

## 2026-12-12 UTC (13 December Sydney) — direct binary size of the raw exact-three reduction

- **Start and readiness.** Fetched `solresol/lean-np-hardness` main at
  `7c033475bbf28c8ecb3533f7dcba83084182c1f6`. The sole worktree was
  clean and no local build was active. Preserved generated `work` at
  `d57008f` and established tracking `main` after checking ancestry.
  Created missing run memory and used the fetched journal for continuity.
  Verified the Start deployment and sourced the published runtime. Elan
  4.2.4, Lean 4.35.0 (`eb6cafb7290e`), Lake 5.0.0-src+eb6cafb and all
  three configuration hashes matched. Installed the nine exact manifest
  revisions only in this checkout's `.lake`, checked their origins and
  clean tracked sources, reused 2,325 cached archives, and checked the nine
  direct mathlib imports. Used the published two-thread runner with its
  2 GiB disk reserve, 12 GiB process-group RSS cap and 30-minute limit.
- **Increment.** In `RawSATToThreeSATSize.lean`, `Chain.chainThree_length`
  counts one output clause per literal occurrence, three per input clause
  and two for the tail. With `L` occurrences and `C` clauses,
  `chainThree_dense_var_le` bounds the index of every emitted variable by
  `2L + 4C + 3`. The source headers and frames give
  `Formula.length_add_vars_length_le_encodedSize`.
  `Formula.exactThree_encode_length_le` charges one outer count frame,
  a five-bit header per triple and three framed packed literals per triple.
  For `N` original bits and `K = max(5, 3N + 2)`,
  `RawCNF.toExactThree_length_le` gives at most
  `2 · bits(K) + 1 + K · (8 + 6 · bits(4K + 1))` output bits.
  The five-row fallback covers even the zero-length input. Added the root
  and audit imports and updated the README, roadmap and theorem status.
- **Comparison and proof experiments.** Read the Coq sibling's
  `SourceAdapter.v` and `CompilerComplexity.v`, and `kSAT.v` in a separate
  read-only checkout of the pinned library at
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8`. They distinguish occurrence
  width from numeric variable bounds. Lean's binary bound uses its own
  encoder. Unfolding `Literal.var` globally hid the induction hypothesis
  on arbitrary literals. Splitting membership at the row append first
  preserved it. Keeping the tail's sum of `Clause.encodedSize` folded
  let occurrence and header bounds add directly in the source-size proof.
- **Verification and ending state.** Targeted build passed 1,517 jobs with
  no new-module warnings. Full `lake build` passed 2,530 jobs. All 1,092
  axiom queries matched their reports, including 12 axiom-free declarations.
  The clause-count theorem uses only `propext` and `Quot.sound`. The four
  other new reports also use `Classical.choice`. The scan of 190 Lean/config
  files found only the existing explanatory `proof_wanted` comment at
  `PolytimeReduction.lean:43`. Checked all 2,047 bit strings through length
  ten and 21 targeted canonical and trailing-bit cases, including repeated
  empty clauses, repeated literals and a variable numbered `2^128`. Each
  output passed independent re-encoding, clause count, exact width, maximum
  index and bit-bound checks. The empty raw word emitted 139 bits.
  Evidence is in `/tmp/np1213-full.log`, `/tmp/np1213-final-cases.log` and
  `/tmp/np1213-verification.json`. Verified on tracking `main` with no proof
  blocker. Run memory records the commit and post-push remote comparison.
- **Next experiment.** Test sharpness on `List.replicate n []`. Its canonical
  input uses one bit per empty clause plus the outer count frame. Each
  successive block starts four variable indices higher. Lower-bound the
  frames in the last half of the blocks to establish a matching worst-case
  binary output-size lower bound.

## 2026-12-13 UTC (14 December Sydney) — sharp worst-case bit size of the raw exact-three map

- **Start and readiness.** The sole worktree of `solresol/lean-np-hardness`
  was clean at `6129b567bd65cb06e1c6b1148fba2f60a0973901`, also the live
  main. Preserved generated `work` at that commit and established tracking
  `main` after checking ancestry. The shared run memory was absent on this
  snapshot. Created it and read the fetched journal. Verified the saved
  Start deployment, the toolchain, manifest and Lake options against the
  starting commit, elan 4.2.4, Lean 4.35.0 at `eb6cafb7290e` and Lake
  5.0.0-src+eb6cafb. Installed all nine exact revisions in this target's
  own `.lake`. All origins matched the archive receipt and all tracked
  dependency sources were clean. Restored 2,325 existing archives, with
  no downloads, and checked all nine direct mathlib imports. Builds used
  the published two-thread runner, 2 GiB disk reserve, 12 GiB process-group
  RSS cap and 30-minute limit.
- **Increment.** In `RawSATToThreeSATLowerBound.lean`,
  `Formula.encode_replicate_empty_length` gives exactly
  `n + 2 · bits(n) + 1` input bits for `n` empty clauses.
  `RawCNF.toExactThree_replicate_empty_length_ge` charges nine literal
  frames per block for any suffix of that family. After skipping `s`
  empty clauses the next fresh base is `1 + 4s`, so each of those packed
  literals costs at least the frame for `2(1 + 4s)`.
  `RawCNF.exists_replicate_empty_toExactThree_length_ge` gives, for every
  budget `N ≥ 13`, a canonical word of length at most `N` whose output has
  at least `N · (2 · bits(N) + 1)` bits. Take `m = (N − 1) / 6` with
  natural division and charge the last half of `2m` empty clauses.
  The first half ensures each charged packed code is at least `N`, and the
  last half supplies at least `N` such frames. The prior upper bound now
  gives tight worst-case output size for inputs of at most `N` bits.
  Added root and audit imports and synchronized README, roadmap and status.
- **Comparison and proof route.** Consulted the sibling's `SourceAdapter.v`
  and `CompilerComplexity.v` plus the separate Coq comparison checkout of
  `kSAT.v` at `14b5f413d2fb7adecde79c5451b483f9a1af59a8`. The Coq
  occurrence-width and encoded-size measures distinguish different costs.
  The lower bound uses the Lean chain, packed indices and binary frames.
  Tracking the sum of encoded row bodies makes prefix removal monotone
  without comparing changing outer headers. The suffix induction works for
  every split, and `Nat.size_le.mpr Nat.lt_two_pow_self` bounds the input
  header in the final budget calculation. The first targeted build passed.
- **Verification and ending state.** The targeted build passed 1,518 jobs
  and full `lake build` passed 2,531 jobs. All 1,095 axiom queries matched
  their reports. Twelve are axiom-free. All three new declarations use only
  `propext`, `Classical.choice` and `Quot.sound`. The scan of 191 Lean/config
  files found only the existing explanatory `proof_wanted` comment at
  `PolytimeReduction.lean:43`. Checked the bundled map's definitional
  agreement with the executable entry point. An independent encoder using
  bit tests compared every output bit on 72 empty-clause counts and checked
  every split at each count. Executable checks covered 250 budgets from 13
  through selected power-of-two boundaries at 1,025 and the malformed empty
  word. At budget 13 the witness has four empty clauses, 11 input bits and
  489 output bits. Evidence is in `/tmp/np1214-{target,full,cases}.log`.
  The increment was verified on tracking `main` with no proof blocker.
  Run memory records the commit and post-push live comparison.
- **Next experiment.** Use
  `MachineRuntime.outputsInTime_output_length_le` on the same witnesses.
  For a fixed finite TM2 computing this exact map, subtract the input
  allowance and bound `time · machinePushBound` below by
  `2 · N · bits(N)` in the worst case. State the resulting machine runtime
  lower bound separately from emitted size.

## 2026-12-14 UTC (15 December Sydney) — actual TM2 step lower bound for the raw exact-three map

- **Start and readiness.** Fetched `solresol/lean-np-hardness` main at
  `29e2e642c58e3670f5bd0a965107a0f8fa1a2fb9`. The only worktree was
  clean, with no concurrent build. Preserved generated `work` at
  `d57008f` and established tracking `main` after checking ancestry.
  Recreated missing run memory from the fetched journal. Verified the
  Start deployment, sourced the shared runtime, and checked elan 4.2.4,
  Lean 4.35.0 (`eb6cafb7290e`), Lake 5.0.0-src+eb6cafb and the three
  config hashes. Installed nine exact dependency revisions in this
  checkout's own `.lake`. Their origins and HEADs match the shared archive
  receipt and their tracked sources are clean. Restored 2,325 existing
  archives and checked the nine direct mathlib imports. Used the published
  two-thread guard with 2 GiB disk reserve, 12 GiB RSS and 30 minutes per command.
- **Increment.** `MachineRuntime.outputs_output_length_le` specializes the
  stack-growth bound to the exact count in a `TM2Outputs` halting witness.
  In `RawSATToThreeSATRuntimeLowerBound.lean`,
  `RawCNF.exists_replicate_empty_toExactThree_steps_ge` gives one canonical
  word for every bit budget `N ≥ 13`, independently of the machine. Its input
  fits the budget and every finite TM2 computing the specified word map
  satisfies `steps · machinePushBound ≥ 2 · N · bits(N)` on it. The input
  allowance covers coincident input and output stacks. For any fixed
  machine, slope and intercept, `exists_replicate_empty_toExactThree_steps_gt_affine`
  gives a canonical input exceeding that affine bound in its own bit length.
  Added root and Audit imports and updated README, roadmap and theorem status.
- **Comparison and proof route.** Consulted the Coq sibling's
  `CompilerComplexity.v` and `SourceAdapter.v` and the library's
  `Complexity/Definitions.v` at `14b5f413d2fb7adecde79c5451b483f9a1af59a8`
  in a separate comparison checkout. Coq packages encoded result size and
  time separately. The Lean lower bound uses the TM2 step witness directly.
  In the first target build, `omega` treated steps on a local word and its
  expanded encoding as distinct terms. Commuting the input allowance and
  cancelling it with `Nat.le_of_add_le_add_right` resolved the goal.
  For the affine corollary, a power-of-two budget makes its digit count
  exceed the affine coefficients times the machine push bound.
- **Verification and ending state.** Targeted build passed 1,519 jobs and
  full `lake build` passed 2,532 jobs. Matched all 1,098 axiom queries to
  their reports. Twelve are axiom-free and the three new reports use only
  `propext`, `Classical.choice` and `Quot.sound`. Scanned 192 Lean/config
  files. The sole match was the existing explanatory `proof_wanted` comment
  in `PolytimeReduction.lean:43`. Integration checks specialized both
  the actual-count bound and the obstruction to an affine time envelope
  to the published machine. Executable checks confirmed excess output
  length at 17 budgets from 13 through 257, including power-of-two
  boundaries. At budget 13 the witness has 11 input bits and 489 output bits.
  The build logs and integration check are in `/tmp/np1215-{target2,full,integration}.log`.
  Verified on tracking `main` with no proof blocker. Run memory records the
  resulting commit and live post-push comparison.
- **Next experiment.** Prove a matching step lower bound on satisfiable
  inputs using repeated positive unit clauses on variable zero. Each
  source row has fixed encoded length and advances the chain's fresh base
  by six. Charge the fresh literal frames in the last half of the blocks.

## 2026-12-15 UTC (16 December Sydney) — the raw exact-three step lower bound on satisfiable inputs

- **Start.** Fetched clean `solresol/lean-np-hardness` main at
  `3d3eae544c26371680972b9a5667a6a26df182a4` after checking ancestry
  from generated `work` at `d57008f`. Preserved that branch. The published
  snapshot lacked run memory and a target `.lake`. Created the memory file,
  read the fetched journal, verified the Start deployment, and sourced
  the shared runtime. The toolchain, manifest and Lake options matched
  the starting commit. Elan 4.2.4, Lean 4.35.0, Lake and all nine exact
  dependency revisions and origins checked out. Their tracked sources were
  clean. Restored 2,325 existing archives with zero downloads and checked
  all nine direct mathlib imports. Used the published two-thread runner
  with a 2 GiB disk reserve, 12 GiB RSS limit and 30 minutes per command.
- **Checked increment.** `RawCNF.exists_replicate_positiveUnit_toExactThree_steps_ge`
  gives, for each budget `N ≥ 13`, one raw SAT yes-instance of at most
  `N` bits on which every finite TM2 computing the exact word map needs
  `steps · machinePushBound ≥ 2 · N · bits(N)`. The affine corollary
  quantifies over the machine's own slope and intercept. The new
  `RawSATToThreeSATUnitLowerBound` module proves acceptance by the
  all-true assignment, the exact input length and the separate output
  lower bound. Each unit block has eleven fresh literal occurrences and
  advances the fresh base by six. For `N ≥ 101` take twice
  `m = (N − 1) / 10` rows and charge the last `m`. Two, five and ten
  rows cover budgets 13–26, 27–48 and 49–100 respectively. The generalized
  `Chain.replicate_suffix_bits_le` also recovers the earlier empty-clause
  bound. Updated the root, Audit, README, roadmap and theorem status.
- **Comparison and experiments.** Read the sibling's `SourceAdapter.v`
  and `CompilerComplexity.v`, and `SAT.v` and `kSAT.v` in a separate
  comparison checkout at the pinned `14b5f413d2fb7adecde79c5451b483f9a1af59a8`.
  Their list semantics preserve repeated clauses and literal occurrences.
  The eleven-frame estimate is uniform in the renamed source literal,
  so it needs no dictionary-index computation. A build started before the
  new module was wired in missed its import and was rerun. Reducing whole
  output bit lists for the three short-budget checks exceeded Lean's
  recursion depth. Rewriting to `Formula.encodedSize_eq` let ordinary
  kernel `decide` check all three within the default limits.
- **Verification and ending state.** Target build passed 1,520 jobs and the
  full build passed 2,533. Matched all 1,105 axiom reports to their
  queries. Twelve are axiom-free and the seven new reports use only
  `propext`, `Classical.choice` and `Quot.sound`. The scan of 193 Lean
  and configuration files found only the pre-existing explanatory
  `proof_wanted` comment. Independent frame counts, decoded width and an
  explicit output assignment agreed for 0–48 rows. All 159 budget tests
  passed, including the three interval changes and power-of-two boundaries.
  At budget 13 two rows use 13 input bits and emit 313 bits. The actual-step
  theorem specialized to the published polynomial-time machine. Evidence is
  in `/tmp/np1216-{target2,full,cases}.log`. Verified on tracking `main`
  with no proof blocker. Run memory records the commit and post-push comparison.
- **Next experiment.** Try a single long satisfiable clause containing
  repeated positive literals on zero. Count the two fresh literal frames
  per link in `Chain.chain` to test whether the same asymptotic obstruction
  persists with only one source clause.

## 2026-12-16 UTC (17 December Sydney) — the raw exact-three lower bound within one clause

- **Starting state.** Live and fetched `solresol/lean-np-hardness` main agreed at
  `954dcff7d97d43724b97981b458df8f5a3acf55c`. Verified clean state and
  ancestry from the sole checkout's generated `work` at `d57008f`, preserved
  that branch, and established tracking `main`. Found no concurrent research.
  The fresh snapshot lacked run memory. Created it and used the fetched log.
- **Readiness.** Verified the Start deployment, sourced the published runtime
  and checked elan 4.2.4, Lean 4.35.0 (`eb6cafb7290e`), Lake 5.0.0-src+eb6cafb
  and the toolchain, manifest and Lake options against the starting commit.
  Installed the nine exact dependency revisions under this target's `.lake`.
  All origins and revisions matched the shared archive receipt, all tracked
  sources were clean, and all nine direct mathlib imports passed. Reused
  2,325 archives with zero downloads. The published guard enforced two Lean
  threads, a 2 GiB disk reserve, 12 GiB process-group RSS and 30 minutes per command.
- **Checked result.** `RawSATToThreeSATClauseLowerBound.lean` proves the source
  length `n + 2 · bits(n) + 4` for one clause of `n` positive zero literals
  and acceptance for every positive width. `Chain.chain_suffix_frames_le`
  charges the two fresh frames of each suffix link independently of the
  source literal. `RawCNF.toExactThree_singleton_suffix_length_ge` carries
  that estimate through dense renaming for arbitrary prefixes and suffixes.
  For every budget `N ≥ 7`, `exists_singleton_replicate_positive_toExactThree_length_ge`
  gives at least `N · (2 · bits(N) + 1)` output bits on an input within budget.
  In `RawSATToThreeSATRuntimeLowerBound.lean`, the separately named
  `exists_singleton_replicate_positive_toExactThree_steps_ge` charges excess
  output to actual halting steps on that word for every machine computing
  this map. Its affine corollary defeats every slope and intercept on the
  same family. Seven is its minimum input length.
- **Proof and comparison.** For `N ≥ 96`, take a clause of width `6m` with
  `m = 13 + (N − 96) / 8` using natural division. After the first `2m`
  links, the last `4m` emit `8m ≥ N` fresh frames whose packed indices are
  each at least `N`. Five fixed widths cover the smaller budgets. Lean
  reserves `prefix` as syntax. Also, simplifying symbolic and constant
  frame widths together hid the concrete zero and one bit costs. Rewriting
  those constants first, and reducing the initial link index `1 + 2`
  to `3` before applying `omega`, closed the goals. Used the Coq sibling's
  `SourceAdapter.v` and `CompilerComplexity.v` and the separate read-only
  comparison checkout at pin `14b5f413d2fb7adecde79c5451b483f9a1af59a8`.
  Its `SAT.v` and `kSAT.v` count literal occurrences, including repetitions.
  All binary size and TM2 step proofs use Lean declarations.
- **Verification and ending state.** Targeted build passed 1,521 jobs and
  full `lake build` passed 2,534. The root and Audit import the new module,
  and README, roadmap and theorem status record its bounds. Matched all
  1,113 audit queries to reports. Twelve were axiom-free and all eight new
  reports used only `propext`, `Classical.choice` and `Quot.sound`. Scanned
  194 Lean/config files, finding only the existing explanatory `proof_wanted`
  comment in `PolytimeReduction.lean:43`. Field counts and decoded row
  widths agreed for source widths 0–64. All 257 budget checks passed and
  the step theorem specialized to the published machine. The smallest
  witness has 7 input bits and 169 output bits. Evidence is in
  `/workspace/scratch/np1217-{target3,full,cases}.log`. Verified increment
  ready for ordinary commit and push on tracking `main`. Run memory records
  the resulting commit and live ref check. No proof blocker.
- **Next experiment.** Bound output length linearly in input bits for the
  single clause of distinct positive variables `0, …, n−1`. First show
  dense renaming preserves those indices. Then compare each link's two
  fresh frames to its source frame and account for the closing rows.

## 2026-12-17 UTC (18 December Sydney) — linear raw output on a consecutive clause

- **Starting state.** Fetched and live `solresol/lean-np-hardness` main agreed
  at `562e92f968460afa61e407c3d4f94c9727c9a1bd`. Checked the sole worktree,
  clean status and ancestry, preserved generated `work` at `d57008f` and
  established tracking `main`. Found no concurrent local research process.
  The fresh snapshot lacked run memory. Created it and used the fetched log.
- **Readiness.** Verified the deployed Start and guard, sourced the shared
  runtime and used absolute Lean 4.35.0 (`eb6cafb7290e`) and Lake
  5.0.0-src+eb6cafb with elan 4.2.4. Toolchain, manifest and Lake option
  hashes matched the starting commit. Installed all nine exact dependency
  revisions only in the target's `.lake` and verified their origins and
  clean tracked sources. Reused 2,325 published archives with zero downloads.
  All nine direct mathlib imports passed. Costly commands used the published
  runner with two Lean threads, a 2 GiB disk reserve, a 12 GiB process-group
  RSS cap and a 30-minute limit per command.
- **Checked result.** New `RawSATToThreeSATRangeSize.lean` defines
  `Formula.positiveRange n`, one clause listing positive variables
  `0, …, n−1`. Its dictionary is `List.range n`, dense renaming is the
  identity, and every positive width is a raw SAT yes-instance. With
  `W(k) = 2 · bits(k) + 1`, the canonical input length is
  `L = 3 + W(n) + ∑ᵢ W(2i)` for `0 ≤ i < n`. At position `i` the three
  link frames cost at most `W(2i) + 2`, `W(2i) + 8` and `W(2i) + 6`.
  The row header adds five bits. `toExactThree_positiveRange_length_overhead`
  bounds the full raw output by `3L + 21n + 7W(n) + 126`, including all
  five additional rows and the output count. `toExactThree_positiveRange_length_le`
  gives `25L` for nonempty clauses and its `_all` companion gives `35L`
  including width zero. These are bit counts for the existing word map.
- **Proof and comparison.** Read the sibling's `SourceAdapter.v` and
  `CompilerComplexity.v`, and `SAT.v` and `kSAT.v` in the separate
  read-only comparison checkout at `14b5f413d2fb7adecde79c5451b483f9a1af59a8`.
  They count list occurrences and distinguish signs from names. Lean's
  proof derives the packed sizes from its binary encoder. On the first
  target build, ordinary simplification left a range lookup indexed by
  `(List.range n)[i]`. An explicit `rw [List.getElem_range]` after
  `Nodup.idxOf_getElem` closed the identity proof. Exposing local let
  bindings before rewriting and expressing the successor width as `n + 2`
  made the final arithmetic use the same bit counts on both sides.
- **Verification and ending state.** Added the root and Audit imports, eight
  axiom queries, and synchronized the README, roadmap and theorem status.
  The target passed 1,518 jobs with no new-module warnings. Full `lake build`
  passed 2,535 jobs. Matched all 1,121 audit queries with reports, allowing
  for line-wrapped axiom lists. Twelve are axiom-free and the eight new
  reports use only `propext`, `Classical.choice` and `Quot.sound`. The scan of
  195 Lean/config sources found only the pre-existing explanatory
  `proof_wanted` comment. For widths 0–64, 127–129 and 255–257, an independent
  binary frame count agreed with Lean for both input and output, and every
  decoded output had exactly `n+5` three-literal rows. Widths zero and one
  take 4 → 139 and 7 → 169 bits, respectively, so 35 and 25 are the smallest
  possible integer factors for their scopes. Rechecked pins, dependency
  sources and the live base. Evidence is in `/workspace/scratch/np-distinct/`
  (`target2.log`, `full.log`, `cases.log`, `review.txt`). Verified on tracking
  `main` for ordinary commit and push. Run memory records the resulting
  commit and post-push live ref comparison.
- **Next experiment.** Generalize to a single clause with pairwise distinct
  variables in any order and with either sign. Dense renaming should send
  each occurrence to its position. Sort the original names for the size
  comparison only: the name at sorted position `i` is at least `i`. This
  would charge the dense payload against the original total even when
  a particular literal has a small name at a late position. Runtime on
  these inputs remains open.

## 2026-12-18 UTC (19 December Sydney) — linear output for a signed clause on distinct names

- **Starting state.** Fetched `solresol/lean-np-hardness` main at
  `d74e2cc84b19d17ebb65700c3cdd17ab4bd27e09`. The sole worktree was clean,
  and generated `work` at `d57008f` was its ancestor. Preserved that branch
  and established tracking `main`. No concurrent local Lean or Git process
  was present at startup. Run memory was absent in the snapshot and was
  created. The fetched roadmap and log supplied continuity.
- **Readiness.** Verified the deployed Start and guard, the three pin/config
  hashes against the base, elan 4.2.4, Lean 4.35.0 (`eb6cafb7290e`) and
  Lake 5.0.0-src+eb6cafb. Installed all nine pinned Git revisions in the
  target's own `.lake`. Verified their origins and clean tracked sources
  before and after the work. All nine direct mathlib imports passed with
  2,325 published cache files and zero archive downloads. Used the guarded
  runner with two Lean threads, 2 GiB disk reserve, 12 GiB process-group
  RSS and a 30-minute limit per command.
- **Checked result.** In `RawSATToThreeSATDistinctSize.lean`,
  `Formula.denseRename_vars_singleton_of_nodup` identifies the dense
  variables with source positions. `encode_positiveRange_length_le_singleton`
  proves the consecutive positive clause minimizes input bits at each width.
  Only the proof sorts the names. The sorted name at position `i` is at
  least `i`, so a monotone frame cost summed in sorted order also bounds
  the original total. `RawCNF.toExactThree_distinct_length_eq` gives the
  positive range's output length at the same width plus exactly two bits
  for a negative first literal. The zero code gains a digit and a prefix
  bit; all other dense original indices have the same frame size for both
  signs. The unchanged fresh rows cancel. Strengthened the range estimate
  by two bits in `RawSATToThreeSATRangeSize.lean`, yielding the sharp
  integer factors 25 for nonempty distinct-variable clauses and 35
  including the empty clause. These bounds concern output bits.
- **Comparison and proof experiments.** Consulted the sibling's
  `SourceAdapter.v` and `CompilerComplexity.v` and read `SAT.v` and
  `kSAT.v` in the separate comparison checkout at
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8`. They separate signs from
  names and count list occurrences. All binary size results here use Lean.
  Projecting fields from a singleton list caused Lean to look under `List`;
  explicit `Formula.encode [c]` and a typed dense clause resolved this.
  Rewrite with `vars_rename` before unfolding `Formula.vars`. For the size
  comparison, `sortedLT_of_nodup` supplies strict order and
  `(perm.map w).sum_nat` transports the cost without reordering the input.
- **Verification and ending state.** Added root and Audit imports and updated
  README, roadmap and theorem status. Target build passed 1,519 jobs without
  new-module warnings. Full `lake build` passed 2,536 jobs. Matched all
  1,127 audit queries to declarations. Twelve are axiom-free. The six new
  reports use only standard axioms; the positional renaming lemma uses
  just `propext` and `Quot.sound`. The scan of 196 Lean/config sources
  found only the existing explanatory `proof_wanted` comment. An
  independent row and frame calculation agreed with the actual Lean output
  on 649 cases, including every order and sign pattern up to width four on
  four fixed names and sparse reversed inputs up to width 65. The empty
  clause takes 4 → 139 bits, positive zero 7 → 169 and negative zero
  9 → 171. Evidence is in `/workspace/scratch/np-distinct-signed/`
  (`target4.log`, `full.log`, `examples.log`, `oracle.py`, `audits.py`).
  Verified increment ready for an ordinary commit and push on tracking
  `main`. Run memory records the resulting commit and live branch check.
- **Next experiment.** Allow each variable at most twice in one clause.
  In sorted occurrence order the name at position `i` is at least
  `⌊i/2⌋`. Compare that lower bound on the source cost with the fresh
  frames and with dense names, whose order now follows last occurrences.
  Linear TM2 runtime on distinct-variable clauses remains open.

## 2026-12-19 UTC (20 December Sydney) — shortest single-clause input with two occurrences per name

- **Starting state.** The clean, sole checkout of `solresol/lean-np-hardness`
  and fetched/live `main` agreed at `861fb123142a5c90fe3ee966c17c51890c72e24c`.
  Checked ancestry, preserved generated `work` at that commit and established
  tracking `main`. No concurrent local research process was active. The
  published snapshot lacked run memory. Created it and used the fetched log.
- **Readiness.** Verified the saved Start and deployed guard. The toolchain,
  manifest and Lake option hashes matched the base. The shared elan 4.2.4
  supplied Lean 4.35.0 (`eb6cafb7290e`) and Lake 5.0.0-src+eb6cafb.
  Installed the nine manifest revisions in the target's own `.lake`, checked
  their origins and clean tracked sources, and passed all nine direct import
  checks. Extracted 2,325 published archives with zero downloads. Used the
  guarded runner with two Lean threads, 2 GiB disk reserve, 12 GiB group
  RSS cap and a 30-minute limit per command.
- **Checked result.** In `CNFPairedClauseSize.lean`,
  `Clause.positivePairedRange n` lists the first `n` positive literals on
  names `0, 0, 1, 1, …`. Its width is exactly `n`, and
  `count_vars_positivePairedRange_le_two` bounds every name's multiplicity.
  For the canonical encoding of this single clause,
  `Formula.encode_positivePairedRange_length` counts
  `3 + W(n) + ∑ᵢ W(2⌊i/2⌋)` bits over `0 ≤ i < n`, where
  `W(x) = 2 · bits(x) + 1`.
  `encode_positivePairedRange_length_le_singleton` proves this is the
  minimum among all signed clauses of width `n` with each name used at
  most twice across both signs. The result includes the empty clause.
- **Proof and comparison.** Sort the names for the input-size comparison.
  The prefix through position `i`, ending in `x`, fits into two copies of
  `List.range (x+1)` by `List.subperm_ext_iff`. Hence `⌊i/2⌋ ≤ x`.
  Monotonicity of frame length, preservation of sums by permutation and
  the sign-bit comparison lift this inequality to the entire encoded word.
  For the attaining clause, an initial combined simplification expanded a
  count to a filter before moving it through a map. Rewriting
  `List.countP_map` first gives a filter on positions, confined to
  `2x` and `2x+1`. Consulted the Coq sibling's `SourceAdapter.v` and
  `CompilerComplexity.v` and the separate comparison checkout of
  `SAT.v` and `kSAT.v` at `14b5f413d2fb7adecde79c5451b483f9a1af59a8`.
  They count signed list entries. The binary frame calculation is proved in Lean.
- **Verification and ending state.** Added root and Audit imports and updated
  README, roadmap and theorem status. The target built in 1,298 jobs without
  warnings in the new module. Full `lake build` passed 2,537 jobs. All 1,131
  axiom queries matched their reports. The new width lemma uses only
  `propext`. The other three use `propext`, `Classical.choice` and
  `Quot.sound`. Scanned 197 Lean/config files and found only the existing
  explanatory `proof_wanted` comment. Independent frame counts matched
  the Lean encoder for all 9,331 signed clauses of widths 0–5 over three
  names. The 3,979 satisfying the occurrence cap attained minima of 4, 7,
  10, 15, 22 and 29 bits by width. Also checked 72 paired widths through
  257 and four additional sparse or mixed-sign cases. Evidence is in
  `/workspace/scratch/np-dec20/` (target2.log, full.log, audit-results.txt,
  case-results.txt and scan.txt). Verified increment prepared on tracking
  `main` for ordinary commit and push. Run memory records the resulting
  commit and post-push live ref check.
- **Next experiment.** Compare the two fresh frames of each existing output
  link at position `i` with the reference input frame for name `⌊i/2⌋`.
  Charging the renamed source literal frames remains a separate output-size
  question. No input-encoding blocker.

## 2026-12-20 UTC — count the fresh frames in single-clause chain links

- **Start and readiness.** The clean, sole checkout of
  `solresol/lean-np-hardness` started at snapshot
  `d57008f626cbce7c95df8ad093539867847c3989`. Preserved generated `work`,
  checked ancestry and fast-forwarded to fetched/live `origin/main` at
  `a33ba39a5dce41f3b272bc0bdc0d8c5978ca2279` before work. No concurrent
  local Lean build. Created the missing run memory and followed the fetched
  journal. Read the deployed Start instructions, verified the deployment and
  sourced the shared runtime. The toolchain, manifest and Lake options matched
  both commits. All nine target-local dependencies matched their pinned
  revisions and origins, with clean tracked sources. Elan 4.2.4 supplied
  Lean 4.35.0 (`eb6cafb7290e`) and Lake 5.0.0-src+eb6cafb.
  The cache restored 2,325 archives with zero downloads, and all nine
  direct Mathlib imports passed. Builds used the standard guard with two Lean
  threads, 2 GiB disk reserve, 12 GiB group RSS and 30 minutes per command.
- **Checked increment.** In `CNFChainFreshFrames.lean`,
  `Chain.chain_encodedSize_from_position` counts the existing link rows
  from any position in a single clause. Each row writes a five-bit count,
  its doubled source literal, then the two frames measured by `freshPairSize`.
  At position `i` their packed values are `4i + 11` and `4i + 6`.
  `freshPairSize_le_paired` charges these to two copies of the positive
  frame for name `⌊i/2⌋`, plus sixteen bits. The additive allowance is
  attained at position one. For width `n` and original packed literal
  payload `P`, `freshPairSize_sum_le_of_count_le_two` gives `2P + 16n`
  for these frames if each name occurs at most twice across both signs.
  `chain_rename_encodedSize_le_of_count_le_two` includes the link headers
  and leaves the doubled, renamed literal cost exact for any renaming.
- **Proof and comparison.** Moved the existing shift estimate from
  `RawSATToThreeSATRangeSize.lean` to `BinaryNatLists.natWireSize_le_add_of_lt_shift`.
  Both fresh codes are below `16 * (2⌊i/2⌋ + 1)`. The previous minimum-input
  theorem supplies the payload comparison after cancellation of both common
  headers. The first targeted build needed an explicit `CNFRenaming`
  import for `Literal.rename`. Mathlib's `List.sum_map_add` and
  `List.sum_map_mul_left` then replaced a separate induction for summing
  the pointwise estimate. Compared the sibling's `SourceAdapter.v` and
  `CompilerComplexity.v` with `SAT.v` and `kSAT.v` at Coq library pin
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8` in a separate comparison
  checkout. Those list definitions count literal occurrences. The specific
  packed bit costs follow from the Lean encoder and chain definitions.
- **Verification and ending state.** Registered the module in the root and
  Audit and updated README, roadmap and theorem status. Targeted build passed
  1,303 jobs with no new-module warnings. Full `lake build` passed 2,538
  jobs. All 1,136 axiom queries matched reports, including 12 axiom-free.
  All five new reports use only `propext`, `Classical.choice`, `Quot.sound`.
  The 198-file Lean/config scan found only the historical `proof_wanted`
  comment at `PolytimeReduction.lean:43`. Executable checks compared
  serialized rows and their last two fields on 9,331 signed clauses of
  widths 0–5, including all 3,979 meeting the cap. They also covered 72
  suffix start/width combinations and the tight position-one bound.
  Logs and executable checks reside in `/workspace/scratch/np_full.log`,
  `np_verification.txt` and `np_fresh_examples.lean`. Live `main` still
  matched the starting research commit before the ordinary commit and push.
  Run memory records the resulting hash and remote verification.
- **Next experiment.** For the dense-renaming instance, group the doubled
  literal frames by dictionary index and use the two-occurrence cap to
  bound their total in original bits. The outer count and fixed rows
  remain for the whole-output estimate. No setup or proof blocker.

## 2026-12-21 UTC — bound the doubled dense literal frames

- **Start and readiness.** The clean generated `work` branch at
  `d57008f626cbce7c95df8ad093539867847c3989` was 31 commits behind
  `origin/main` with no local-only commits. Preserved `work`, confirmed
  ancestry, and established tracking `main` at fetched/live
  `95c31b9e7d33fa4ccda20513677cbc2596a29f34`. One worktree, no concurrent
  build. The snapshot lacked shared run memory, so created it and used
  this fetched journal for continuity. Verified the deployed Start and guard,
  sourced runtime `env.sh`, and checked the toolchain, manifest and Lake
  options against both commits. Verified elan 4.2.4, Lean 4.35.0
  (`eb6cafb7290e`), Lake 5.0.0-src+eb6cafb, and all nine exact dependency
  revisions, origins and clean tracked sources in the target's own `.lake`.
  The cache restored 2,325 archives with zero downloads. All nine direct
  Mathlib imports passed. The build guard used two Lean threads, a 2 GiB
  disk reserve, a 12 GiB group RSS limit and 30 minutes per command.
- **Increment.** `Chain.doubledDenseFrameSum_le_of_count_le_two` in
  `CNFChainDenseFrames.lean` bounds the doubled source frames for the
  singleton formula's actual dense dictionary by `P + 6n` bits. Here `n`
  is the clause width, each name occurs at most twice counting both signs,
  and `P` counts all original framed literal codes. Sort the dense names
  only for the proof. If the name at position `i` is `x`, then every
  member of `range x` occurs in the preceding prefix, so `x ≤ i`.
  Either sign gives a packed code at most `4x + 1`, below
  `8(2⌊i/2⌋+1)`. The shift estimate costs six bits over the paired
  reference frame. Factored the existing input payload inequality into
  `Clause.pairedFrameSum_le_of_count_le_two` in `CNFPairedClauseSize.lean`
  and used it directly in both the new proof and `CNFChainFreshFrames.lean`.
  Updated root and Audit imports, README, roadmap and theorem status.
- **Proof and comparison.** A first build of the old fresh-frame module
  overlapped the helper extraction and saw the previous dependency artifact.
  Rebuilding in dependency order resolved it. The first new-module build
  unfolded the singleton variable list before the renaming rewrite could
  match. Applying `Formula.vars_rename` explicitly before simplification
  closed the goal. Consulted the Coq sibling's `SourceAdapter.v` and
  `CompilerComplexity.v`, plus `SAT.v` and `kSAT.v` in a separate read-only
  comparison checkout at `14b5f413d2fb7adecde79c5451b483f9a1af59a8`.
  Those sources distinguish signs and count list occurrences. The packed
  frame estimate uses the pinned Lean encoder.
- **Verification and ending state.** Targeted build passed 1,304 jobs with
  no warnings in the new module. Full `lake build` passed 2,539 jobs.
  All 1,138 axiom reports matched their queries, including 12 axiom-free
  reports. Each new declaration uses only `propext`, `Classical.choice` and
  `Quot.sound`. The scan of 199 Lean/config files found only the existing
  explanatory `proof_wanted` comment. Checked the actual encoded first
  fields of the link rows for all 3,979 capped clauses among 9,331 signed
  clauses of widths 0–5 over three names. Added spot checks in the scratch
  harness for opposite dictionary/source orders, repeated negative zero,
  a 131-bit name and 13 mixed-sign widths through 256. Final pins, tracked
  dependency sources and `git diff --check` passed. Evidence is in
  `/workspace/scratch/np-dec21/` (target2.log, full.log, axioms.txt,
  scan.txt, examples.lean and examples.log). The verified increment is ready
  for ordinary commit and push on tracking `main`. Run memory records
  the resulting hash and the local/tracking/live ref comparison.
- **Next experiment.** The established fresh and doubled-source bounds
  together with the headers give `3P + 27n` bits for all link rows.
  Account for the outer count and the five fixed rows to bound the entire
  serialised output on this family. No blocker for the literal-frame bound.

## 2026-12-22 UTC — whole binary output for a clause with at most two occurrences per name

- **Start and readiness.** GitHub identified repository 1311652678 as
  `solresol/lean-np-hardness` with default branch `main`. The clean generated
  `work` at `d57008f626cbce7c95df8ad093539867847c3989` was an ancestor of
  fetched and live `main`, 32 commits behind with no local-only commits. Preserved
  it and created tracking `main` at `3e621d33d1ff500018c5ed620e17b758a74a5d4e`
  in the existing worktree. This snapshot lacked shared run memory, so created
  it and resumed from the fetched journal. The Cloud source matched the current
  published config. The deployed Start checks passed. Sourced runtime `env.sh`
  and verified unchanged toolchain, manifest and Lake option hashes from
  the generated branch through the starting commit. Elan 4.2.4, Lean 4.35.0
  (`eb6cafb7290e`) and Lake 5.0.0-src+eb6cafb matched. Installed the nine
  missing packages at their exact manifest commits in the target's own
  `.lake`. Their URLs and revisions matched the shared archive receipt, and
  tracked dependency sources were clean before and after the build. All
  nine direct Mathlib imports passed. The cache restored 2,325 archives
  without downloading any. The published runner used two Lean threads,
  a 2 GiB disk reserve, 12 GiB process-group RSS and 30 minutes per command.
- **Checked result.** In `RawSATToThreeSATRangeSize.lean`,
  `Chain.encode_chainThree_singleton_length` separates the exact sum of
  link-row sizes from `singletonFramingSize n` for any width-`n` clause.
  The outer frame encodes `n + 5`. The two opening rows cost 42 bits, and
  the three closing rows contribute 15 header bits plus nine literal frames.
  `singletonFramingSize_le` bounds the total outside the links by
  `10 * natWireSize n + 135`. The existing range-clause proof now uses the
  same framing theorem. In `RawSATToThreeSATCountTwoSize.lean`,
  `RawCNF.toExactThree_length_le_of_count_le_two` adds the link budget
  `3P + 27n`, with `P` the original framed literal payload. The public
  `toExactThree_count_le_two_length_le` bounds the complete raw output
  by 25 times the original input for positive width.
  `toExactThree_count_le_two_length_le_all` gives 35 at all widths.
  The least possible integer factors are witnessed by positive zero
  (7 input bits, 169 output bits) and the empty clause (4 and 139).
  Added root and Audit imports and synchronized README, roadmap and theorem status.
- **Proof and design comparison.** The only one-bit packed literal is
  positive zero. Charging a two-bit deficit to each occurrence of name
  zero gives `3n ≤ P + 2 * c.vars.count 0`, even for a mixed-sign clause.
  With the cap, `3n ≤ P + 4`. At width at least two the source width header
  contributes at least five bits. The existing distinct-name result handles
  width one. Read the Coq sibling's `SourceAdapter.v` and
  `CompilerComplexity.v`. Upstream `SAT.v` and `kSAT.v` at the sibling's
  pin `14b5f413d2fb7adecde79c5451b483f9a1af59a8` count list entries,
  including repeats. The binary bit counts here use the pinned Lean serializer.
- **Verification and obstacles.** The initial targeted proof built with
  one deprecation warning. Replaced `if_pos` with `ite_eq_left`. The final
  target passed 1,523 jobs and full `lake build` passed 2,540, with no
  warnings in either touched proof module. Matched all 1,143 axiom queries
  to their reports, including 12 axiom-free reports. All five new reports
  list `propext`, `Classical.choice` and `Quot.sound`. The audit log wraps
  some axiom lists and two existing names end in a question mark. The scratch
  verifier handles both before comparing the full query and report multisets.
  The 200-file source/config scan found the existing explanatory
  `proof_wanted` comment at `PolytimeReduction.lean:43` and no other hits.
  Executable checks serialized and counted the five non-link rows separately
  on all 9,331 clauses of widths 0–5 over three signed names, including
  all 3,979 capped clauses. They checked the link and ratio bounds for the
  capped cases, both sharpness examples, and 17 further widths through 256
  with paired mixed-sign names offset by `2^130`. Final pin,
  dependency and diff checks passed. Local evidence is in
  `/workspace/scratch/np-dec22/` (target2.log, full.log, axioms.txt,
  scan.txt, examples.lean, examples-final.log and final-pins.log).
- **Ending state and next target.** Verified increment prepared for an
  ordinary commit and push on tracking `main`. Run memory records the exact
  resulting commit and the local, tracking and live comparison after push.
  The whole-output size estimate is complete on the capped singleton family.
  Next measure the unary intermediate produced by dense renaming on the paired
  positive range in original binary input bits. This gives a concrete target
  for a separate restricted-family runtime analysis.

## 2026-12-23 UTC — unary intermediate length on the paired positive range

- **Start and readiness.** The clean generated `work` branch at
  `d57008f626cbce7c95df8ad093539867847c3989` was 33 commits behind
  `solresol/lean-np-hardness` main with no local-only commits. Kept it
  and established tracking `main` at the fetched and live starting commit
  `91c018fb21cfd83348068fddb3b72391a6be54e8` after checking ancestry,
  configuration hashes, worktrees and local processes. Created the
  missing shared memory and resumed from the fetched journal. Verified the
  deployed Start files and sourced the published runtime. Elan 4.2.4, Lean
  4.35.0 (`eb6cafb7290e`), Lake 5.0.0-src+eb6cafb and the unchanged Lake
  options matched. Installed the nine pinned Git dependencies into the
  target's own `.lake` and checked all origins, revisions and tracked
  sources against the manifest and archive receipt. Restored 2,325 cached
  archives with zero downloads and checked all nine direct Mathlib imports.
  The published runner used two Lean threads, a 2 GiB disk reserve,
  12 GiB process-group RSS ceiling and 30 minutes per command.
- **Result.** In `CNFPairedUnarySize.lean`, the dictionary of the positive
  clause on `0, 0, 1, 1, …` is the range up to `⌈n/2⌉` (exclusive).
  `Formula.variableDictionary_positivePairedRange` and
  `denseRename_positivePairedRange` show each occurrence keeps its
  original name. `denseRename_positivePairedRange_unary_length` counts
  all signs, marks and the final clause terminator. Widths `2m` and `2m+1`
  use `m(m+1)+1` and `(m+1)²+1` symbols, respectively.
  `denseRename_positivePairedRange_unary_length_lower` proves
  `(N−3)² ≤ 4U · natWireSize(N)²` for `N` original input bits and `U`
  unary symbols. Every packed literal code is at most the clause width,
  so the width frame and payload cost at most `(n+1) · natWireSize(n)`.
  The constant three is the outer formula header. Added the root import,
  four permanent axiom queries, and README, roadmap and theorem status entries.
- **Comparison and proof experiments.** Read the Coq sibling's
  `SourceAdapter.v` and `CompilerComplexity.v`. At its exact complexity
  pin `14b5f413d2fb7adecde79c5451b483f9a1af59a8`, `SAT.v` defines a
  clause as a list of signed names and `kSAT.v` measures width in list
  entries. The unary and binary lengths here use the actual Lean encoders.
  For dictionary order, `List.dedup_sublist` preserves sortedness and
  `SortedLT.eq_of_mem_iff` identifies the range. In the first target build,
  simplification distributed the sum of sign-plus-marks and canceled the
  terminator before the closed-form lemma could rewrite it. Applying the
  same simplification to the lemma and goal resolved the mismatch. Used
  `ring_nf` and `omega` on each parity branch with the existing imports.
- **Verification and ending state.** The final target passed 1,301 jobs
  without warnings in the new module. Full `lake build` passed 2,541 jobs.
  All 1,147 axiom reports matched the checked queries, with 12 axiom-free
  reports. The four new theorems use only `propext`, `Classical.choice`
  and `Quot.sound`. The 201-file Lean/configuration scan found only the
  historical `proof_wanted` comment at `PolytimeReduction.lean:43`.
  Executable checks measured both encoders on every width from 0 through 128
  and on 255–257 and 511–513. Width 512 gives 8,728 binary input bits and
  65,793 unary symbols. Final pins and tracked sources passed again.
  Build, audit and example logs are in `/workspace/scratch/np-dec23/`.
  The verified increment is ready for an ordinary commit and push on tracking
  `main`. Shared memory records the resulting commit and remote comparison.
- **Next experiment.** Apply `MachineRuntime.outputs_output_length_le` to
  the binary-to-unary dense renamer. Charge the excess of unary symbols over
  input bits to actual steps times the machine's per-step push bound. This
  would give a time lower bound for machines that materialize this intermediate.

## 2026-12-24 UTC (25 December Sydney) — halting steps for dense unary renaming

- **Continuity and setup.** Confirmed `solresol/lean-np-hardness` and live
  `main` at `a7d91a6736fc74eee0091b9970c98dce2900ba08`. The clean
  generated `work` at `d57008f626cbce7c95df8ad093539867847c3989` was
  34 commits behind with no local-only commits. Preserved it and established
  tracking `main` in the sole worktree. No concurrent local build was
  present. Created the missing run memory and resumed from the fetched log.
  Verified the deployed Start files and guarded runner, sourced runtime
  `env.sh`, and checked all three configuration hashes against both commits.
  Elan 4.2.4, Lean 4.35.0 (`eb6cafb7290e`) and Lake 5.0.0-src+eb6cafb
  matched. Installed the nine exact manifest revisions in the target's
  `.lake`. Origins and pins match the shared archive receipt. All nine
  direct Mathlib imports passed after restoring 2,325 cached archives
  with zero downloads. Commands used the published runner with two Lean
  threads, a 2 GiB disk reserve, 12 GiB process-group RSS and a 30-minute limit.
- **Result.** In `MachineRuntimeBounds.lean`, the new
  `outputs_output_length_le_of_ne` charges the entire output length to
  actual halting steps when the output stack starts separate from input.
  In `DenseFormulaRenameRuntimeLowerBound.lean`, a shared stack would give
  an equivalence between the four unary symbols and the two input bits.
  Their cardinalities rule this out for every machine computing the
  encoded map. Thus `unary_length_le_steps_mul_pushBound` proves `U ≤ T K`
  for every input formula, with `U` unary output symbols, `T` actual
  steps and `K` the machine's per-step push bound.
  `positivePairedRange_steps_ge` gives `m(m+1)+1 ≤ T K` at width `2m`
  and `(m+1)²+1 ≤ T K` at width `2m+1`.
  `positivePairedRange_steps_lower_of_input_length` gives
  `(N−3)² ≤ 4 T K · natWireSize(N)²` in original binary input bits `N`.
  Updated root and audit imports, README, roadmap and theorem status.
- **Proof and comparison.** Applying `evalsTo_stack_length_le` at the
  output stack simplifies the initial length to zero. `Equiv.cast` on
  the hypothetical stack equality and `Fintype.card_congr` supply the
  alphabet contradiction. The first targeted proof build passed. Read
  the Coq sibling's `SourceAdapter.v` and `CompilerComplexity.v`.
  In a separate read-only checkout of its complexity-library pin
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8`, `SAT.v` measures
  clause size in list entries and `kSAT.v` gives a separate cost for
  checking width. The stack and step bounds here use Lean's TM2 model.
- **Verification and ending state.** The target passed 1,302 jobs and the
  full `lake build` passed 2,542. The new declarations emitted no
  warnings. All 1,151 axiom reports matched their queries, including
  12 axiom-free reports. Each new report lists only `propext`,
  `Classical.choice` and `Quot.sound`. The 202-file Lean/configuration
  scan found only the explanatory `proof_wanted` comment in
  `PolytimeReduction.lean` at line 43. A separate Lean check applied
  the bit-length theorem directly to the existing timed witness
  `DenseFormulaRename.computableInPolyTime.outputsFun`. Executable
  checks compared the actual encoders with the size formulas at widths
  0–128, 255–257 and 511–513. Width zero emits one terminator, and
  width 512 takes 8,728 input bits to 65,793 output symbols. Final
  configuration hashes, dependency revisions and tracked sources passed.
  Local evidence is in `/workspace/scratch/np-dec25/` (`target.log`,
  `full.log`, `verification.txt`, `examples.lean`, `examples.log`
  and `final-pins.log`). The increment is ready for ordinary commit and
  push on tracking `main`. Run memory records the resulting hash and
  the local, tracking and live comparison.
- **Next experiment.** For a fixed machine, exhibit a paired positive
  width whose actual step count exceeds any supplied `aN + b`. Combine
  the even-width quadratic push requirement with an upper bound on
  the binary size at widths that are powers of two.

## 2026-12-25 UTC (26 December Sydney) — paired widths exceeding affine renaming time

- **Starting state.** Live `solresol/lean-np-hardness` main was
  `4a7588ccc638e2f761b255b38cf9a024955dfc3f`. The clean generated
  `work` was 35 commits behind with no local-only commits. Preserved it and
  established tracking `main` after verifying ancestry, the sole worktree
  and the absence of concurrent local research processes. The fresh snapshot
  had no run memory, so the fetched journal supplied continuity.
- **Readiness.** Checked the deployed Start instructions and runner,
  sourced runtime `env.sh`, and verified the toolchain, manifest and Lake
  options against both Git revisions. Used elan 4.2.4, Lean 4.35.0
  (`eb6cafb7290e`) and Lake 5.0.0-src+eb6cafb. Installed the nine exact
  Git dependencies into the target's own `.lake`. All origins and revisions
  matched the shared archive receipt, and all tracked dependency sources
  were clean. All nine direct Mathlib imports passed after restoring 2,325
  cached files with zero downloads. Builds used the published runner with two
  Lean threads, 2 GiB free disk reserve, 12 GiB process-group RSS and 30
  minutes per command.
- **Result.** `CNFPairedClauseSize.lean` exposes
  `Formula.encode_positivePairedRange_length_le`, the bound
  `N ≤ 3 + (n+1) · natWireSize(n)` on the original binary input.
  `CNFPairedUnarySize.lean` reuses it in the earlier square bound and in
  `Formula.exists_positivePairedRange_unary_length_gt_affine`.
  Given natural coefficients `s,t`, choose `k = 6s+t+2` and half-width
  `m = 4^k`. The width header uses `4k+5` bits, so the input fits in
  `m(12k+18)` bits. Mathlib's `Nat.two_mul_sq_add_one_le_two_pow_two_mul`
  gives `2k²+1 ≤ m`, hence `sN+t ≤ m²`. The unary output uses exactly
  `m(m+1)+1` symbols. In `DenseFormulaRenameRuntimeLowerBound.lean`,
  `DenseFormulaRename.exists_positivePairedRange_steps_gt_affine` applies
  that output theorem with `s=aK` and `t=bK`, where `K` is the machine's
  per-step push bound. This gives an actual halting time `T > aN+b` on one
  canonical even-width clause. Added the three permanent queries in
  `Audit.lean` and updated README, roadmap and theorem status.
- **Comparison and proof experiment.** Read the sibling's `SourceAdapter.v`
  and `CompilerComplexity.v` and its external complexity library at
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8` in a separate comparison
  checkout. Coq's `kCNF_clause_length` counts literal occurrences, while
  `kCNF_decb_time_bound` measures time in its term encoding. The present
  bounds use Lean's binary frames, unary symbols and TM2 steps. In the first
  target build, rewriting by `pow_succ'` already closed the dyadic-width
  equality. Removing the trailing `rfl` resolved the sole error.
- **Verification and ending state.** The final target passed 1,302 jobs
  and full `lake build` passed 2,542. All 1,154 axiom reports matched
  their queries, with 12 axiom-free reports. Each new declaration uses
  only `propext`, `Classical.choice` and `Quot.sound`. The scan of 202
  project Lean/configuration files found only the existing explanatory
  `proof_wanted` comment at `PolytimeReduction.lean:43`. The changed
  modules have no warnings. A separate Lean check specialized the step
  theorem to `DenseFormulaRename.computableInPolyTime.outputsFun`.
  Executable guards checked the input bound at every width from 0 to 128,
  and both actual encoder lengths at widths 0, 32, 128 and 512. All final
  pin and dependency checks passed. Evidence is in
  `/workspace/scratch/np-dec26/` (`target-final.log`, `full.log`,
  `examples.lean`, `examples.log`, `verification.txt`, `final-pins.log`).
  Verified increment ready for ordinary commit and push on tracking
  `main`. The run memory records the resulting hash and live comparison.
- **Next experiment.** Extend the existence result to all sufficiently
  large paired widths. Place each width between two powers of two to bound
  its frame size, and use the exact odd-width output formula for that case.

## 2026-12-26 UTC (27 December Sydney) — an affine step threshold for every paired width

- **Starting state.** The fetched `solresol/lean-np-hardness` main was
  `c74cf88fd4036e99379bd619fb6156dea659599c`. The clean generated `work`
  at `d57008f` was its ancestor. Preserved that branch and established
  tracking `main` after checking the sole worktree, local processes and
  unchanged configuration. The fresh snapshot had no run memory. Created
  the file and used the fetched journal and roadmap for continuity.
- **Readiness.** Verified the deployed runner and Start instructions,
  sourced `runtime/env.sh` and checked the three configuration hashes
  against the starting commit. Used elan 4.2.4, Lean 4.35.0
  (`eb6cafb7290e`) and Lake 5.0.0-src+eb6cafb. Installed the nine exact
  manifest dependencies into this target's `.lake`. All origins and HEADs
  matched the shared archive receipt and the tracked sources were clean.
  The nine direct Mathlib imports passed after 2,325 cached files were
  restored with zero downloads. Guarded commands used two Lean threads,
  2 GiB disk reserve, a 12 GiB process-group RSS cap and 30 minutes each.
- **Increment.** In `CNFPairedUnarySize.lean`,
  `Formula.positivePairedRange_unary_length_gt_affine_of_width` proves
  `sN+t < U` for every width `n ≥ 2 · 4^(6s+t+2)`. With
  `k = (n.size−2)/2` and `m = n/2`, the width frame uses at most
  `4k+7` bits and the full binary input fits in `(m+1)(8k+17)` bits.
  `Nat.lt_size` gives `4^k ≤ m`. Writing `k = 6s+t+2+d` and applying
  `Nat.two_mul_sq_add_one_le_two_pow_two_mul` gives
  `s(8k+17)+t ≤ m`. The exact output formula
  `U = (m+1)⌊(n+1)/2⌋+1` closes both parities. This avoids an assumption
  that the ratio of the two encoder lengths is monotone.
  In `DenseFormulaRenameRuntimeLowerBound.lean`,
  `DenseFormulaRename.positivePairedRange_steps_gt_affine_of_width`
  applies the size theorem at `s=aK`, `t=bK` and charges output to the
  machine's actual pushes. The former even witness is the inclusive
  threshold. Both existing existence theorems now specialize the new
  statements at equality. Added permanent queries in `Audit.lean` and
  updated the README and roadmap.
- **Comparison and proof experiment.** Read the sibling's
  `SourceAdapter.v` and `CompilerComplexity.v`. The latter bounds clause
  list length by encoded term size. In a separate read-only checkout of
  its library pin `14b5f413d2fb7adecde79c5451b483f9a1af59a8`,
  `SAT.v` counts clause entries and `kSAT.v` bounds the width check in
  the term encoding. The digit-count argument here uses Lean's binary
  frames. The first targeted build passed all 1,302 jobs.
- **Verification and ending state.** Full `lake build` passed 2,542 jobs.
  Each new theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
  All 1,156 audit reports matched their queries, including 12 axiom-free
  reports. The audit parser needed to strip indentation from multiline
  lists of axioms. The 202-file Lean/config scan found the one existing
  explanatory `proof_wanted` comment at `PolytimeReduction.lean:43`.
  The changed modules emitted no warnings. A separate Lean check applied
  the step theorem directly to `DenseFormulaRename.computableInPolyTime.outputsFun`
  and specialized the size theorem at the threshold and its odd successor
  for arbitrary coefficients. Executable checks used the actual encoders
  at 18 widths from 0 to 513. Widths 511, 512 and 513 respectively gave
  8,707, 8,728 and 8,749 input bits and 65,537, 65,793 and 66,050 output
  symbols. Rechecked all pins, dependency origins, revisions and tracked
  sources, and updated theorem status. No proof or build blockers.
  Local evidence is in `/workspace/scratch/np-dec27/`, including
  `target.log`, `full.log`, `verification.txt`, `examples.lean`,
  `examples.log` and `final-pins.log`. The verified changes are ready
  for the ordinary commit and push to tracking main. The run memory
  records the resulting commit and live comparison.
- **Next experiment.** Bound the growth of the binary length between
  consecutive paired widths, including each width-header digit transition.
  Use it to select a width with input length in `(B/2, B]` for every
  sufficiently large bit budget `B`.

## 2026-12-27 UTC (28 December Sydney) — a paired clause within every binary budget from four bits

- **Starting state.** Fetched and verified `solresol/lean-np-hardness`
  (ID 1311652678), main at `8c84bfbe0b077f2aa9267b56e86aa78cc8803ca6`.
  The clean generated `work` at `d57008f` was an ancestor. Checked the
  sole worktree, local processes and live ref before establishing tracking
  `main`. The fresh snapshot lacked run memory, so the fetched journal
  supplied continuity. Created the run memory.
- **Goal and result.** For the original binary encoding of one paired
  positive clause, write `N(n)` for the bit length at width `n` and
  `w(n) = natWireSize n`. In `CNFPairedClauseSize.lean`,
  `Formula.encode_positivePairedRange_succ_length` gives the exact
  increase `w(2⌊n/2⌋) + (w(n+1) − w(n))`. The literal frame fits
  in `w(n)` bits. The header can gain one binary digit, which costs
  two bits. Thus `Formula.encode_positivePairedRange_succ_length_le`
  gives `N(n+1) ≤ N(n) + w(n) + 2`, including digit transitions.
  `Formula.exists_positivePairedRange_length_in_budget_of_width` chooses
  the greatest width that fits, retaining any prescribed minimum that
  fits. Its successor exceeds the budget, and the three-bit singleton
  header gives `3 + w(n) ≤ N(n)`. Hence `N(n) ≤ B < 2N(n)`.
  `Formula.exists_positivePairedRange_length_in_budget` specializes this
  to all `B ≥ 4`, using the four-bit width-zero input. Added four
  permanent queries in `Audit.lean` and updated README, roadmap and
  theorem status.
- **Comparison and proof experiment.** At read-only Coq commit `4345c39`,
  `SourceAdapter.v` counts clause entries and `CompilerComplexity.v`
  bounds clause length by encoded term size. Lean's formula encoder
  supplies the width frame and the new literal here. In the first target
  build, `omega` treated `natWireSize n.succ` and `natWireSize (n+1)`
  as distinct atoms. Giving width monotonicity the literal `n+1` type
  in the goal closed the proof.
- **Checks.** Verified the deployed Start instructions and guarded runner,
  sourced `runtime/env.sh`, and checked the toolchain, manifest and Lake
  options against both starting Git revisions. Used elan 4.2.4,
  Lean 4.35.0 (`eb6cafb7290e`) and Lake 5.0.0-src+eb6cafb. Installed
  the nine pinned dependencies in this checkout's own `.lake`. Origins,
  HEADs and clean tracked sources passed again after the build. The nine
  direct Mathlib imports passed after restoring 2,325 archives with zero
  downloads. Builds used two Lean threads, a 2 GiB disk reserve, a 12 GiB
  process-group RSS limit and a 30-minute limit per command.
  Final target build passed 1,298 jobs and full `lake build` passed 2,542.
  All 1,160 audit queries matched, with 12 axiom-free reports. Each new
  query used only `propext`, `Classical.choice` and `Quot.sound`. The
  202-file scan found only the existing explanatory `proof_wanted`
  comment at `PolytimeReduction.lean:43`. The changed modules were
  warning-free. Lean checked the actual encoder on all 514 transitions
  from width 0 through 513 and every intervening budget from width 0 up
  to, but excluding, the length at width 128. Separate examples recover
  the previous inclusive machine threshold, preserve an arbitrary unary
  threshold when selecting the width, and verify the four-bit lower limit.
- **Ending state and next experiment.** The verified increment is ready
  for an ordinary push to tracking main. Local logs, checks and examples
  are under `.scratch/daily-20261227/`. The run memory records the exact
  resulting commit and live main check. No proof or build blockers.
  Next apply the minimum-width theorem at the machine threshold for
  slope `2a` to obtain actual time `T > aB+b` on an input fitting every
  sufficiently large supplied budget `B`.

## 2026-12-28 UTC (29 December Sydney) — dense unary renaming time in a supplied bit budget

- **Starting state.** Live `solresol/lean-np-hardness` main matched the
  28 December baseline `5addc48dd280a6adf37f2efed27fc6f318523007`.
  The clean generated `work` branch was 38 commits behind and had no
  commits ahead. Checked worktrees and processes, preserved that branch,
  and established tracking `main`. The fresh snapshot lacked run memory.
  Created it and consulted the fetched journal for continuity.
- **Result.** In `DenseFormulaRenameRuntimeLowerBound.lean`,
  `DenseFormulaRename.exists_positivePairedRange_steps_gt_affine_in_budget`
  gives one paired clause with binary length `N ≤ B < 2N` and actual
  halting time `T > aB+b` for each sufficiently large budget `B`.
  For a fixed finite TM2 computing binary-to-unary dense renaming and
  per-step push bound `K`, the inclusive budget threshold is the binary
  length at width `2 · 4^(6(2a)K + bK + 2)`. The minimum-width budget
  theorem selects an input to which the width theorem at slope `2a`
  applies. Multiplying `B ≤ 2N` by `a` preserves the weak inequality,
  and the width theorem supplies the strict step bound even at `a = 0`.
  Added the permanent query in `Audit.lean` and updated the README,
  roadmap and theorem status.
- **Comparison.** The read-only Coq sibling at `4345c39` keeps clause
  occurrences in `SourceAdapter.v` and bounds their number by encoded
  term size in `CompilerComplexity.v`. Its external library at
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8` expresses
  `kCNF_clause_length` in list entries and `kCNF_decb_time_bound` in
  term size. Used a separate comparison checkout. The Lean statement
  measures the original binary frame and actual TM2 halting steps.
- **Readiness.** Verified the deployed Start instructions and runner,
  sourced `runtime/env.sh`, and checked the toolchain, manifest and Lake
  options against both starting Git revisions. Used elan 4.2.4, Lean
  4.35.0 (`eb6cafb7290e`) and Lake 5.0.0-src+eb6cafb. Restored all nine
  pinned Git packages into this checkout's own `.lake`. Their origins and
  revisions match the shared archive receipt. The nine direct Mathlib
  imports loaded after restoring 2,325 cached files with zero downloads.
  The guarded builds used two Lean threads, a 2 GiB disk reserve, a
  12 GiB process-group RSS limit and 30 minutes per command.
- **Checks and proof experiments.** The new theorem passed the first
  targeted build (1,302 jobs) and the full build (2,542 jobs). Both changed
  Lean modules built without warnings. All 1,161 audit queries matched,
  including 12 axiom-free reports. The new theorem uses only `propext`,
  `Classical.choice` and `Quot.sound`. The scan of 202 tracked Lean files,
  including the Lake configuration, found only the explanatory
  `proof_wanted` comment at `PolytimeReduction.lean:43`. Rechecked all
  dependency origins, revisions and clean tracked sources after the build.
  A separate Lean client derived the explicit quantifier order
  `∃ B₀, ∀ B ≥ B₀, ∃ n, …` and applied the bound at the width-32 budget
  to the concrete polynomial-time machine with `a = b = 0`. Initial
  simplification in the concrete example left a numeric power and the
  forgetful machine projections opaque. Deciding `2 · 4² = 32` and
  unfolding those projections gave the bound on the original run's steps.
- **Ending state and next experiment.** Verified increment ready for a
  normal commit and push to tracking `main`. The run memory records the
  resulting commit and live ref. Build logs, the separate Lean client and
  audit evidence are under `/workspace/scratch/np-20261229/`. No remaining
  proof or build blocker. Next use the same budget witness with
  `positivePairedRange_steps_lower_of_input_length` to test the bound
  `(B−6)² ≤ 16 T K · natWireSize(B)²` for every budget from four bits.

## 2026-12-29 UTC (30 December Sydney) — squared step bound in every paired input budget

- **Starting state.** Fetched and live `solresol/lean-np-hardness` main
  agreed at `6139ab8f1414a096b6865587101a3dd5e66cb07e`. The generated
  `work` branch was clean and 39 commits behind with none ahead. After
  checking ancestry, worktrees and processes, fast-forwarded it and
  established local `main` tracking `origin/main`. The snapshot lacked
  daily memory, so created the file and read the fetched journal.
- **Result.** In `DenseFormulaRenameRuntimeLowerBound.lean`,
  `DenseFormulaRename.positivePairedRange_steps_lower_of_budget` proves
  `(B−6)² ≤ 16 T K · natWireSize(B)²` whenever the paired input length
  satisfies `N ≤ B < 2N`. Here `T` counts actual halting steps and `K`
  bounds pushes per step. `exists_positivePairedRange_steps_lower_in_budget`
  chooses one width for each `B ≥ 4` before quantifying over all finite
  TM2s computing binary-to-unary dense renaming. The left side uses
  natural subtraction and is zero at budgets 4 through 6. Added both
  queries to `Audit.lean` and updated README, roadmap and theorem status.
- **Proof and comparison.** Squaring `B−6 ≤ 2(N−3)` costs a factor of four
  on top of the input-length bound. `BinaryNatLists.natWireSize_mono`
  then replaces `N` by `B` in the frame size. Initially `omega` treated
  `F.encode.length` and the explicit singleton's length as distinct.
  Using `change budget < 2 * N at half` aligned the two expressions.
  In the read-only Coq sibling at `4345c39`, `SourceAdapter.v` preserves
  repeated entries and `CompilerComplexity.v` bounds clause length by
  encoded term size. The separate library checkout at its pin
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8` likewise distinguishes
  `kCNF_clause_length` from the term-size bound `kCNF_decb_time_bound`.
  The Lean proof uses the canonical binary input and the TM2 run.
- **Readiness.** Verified the deployed Start instructions and runner,
  sourced `runtime/env.sh` and checked all three configuration hashes
  against the snapshot and main. Used elan 4.2.4, Lean 4.35.0
  (`eb6cafb7290e`) and Lake 5.0.0-src+eb6cafb. Installed the nine pinned
  Git dependencies in this checkout's own `.lake`. Origins and revisions
  matched the archive receipt. All nine direct Mathlib imports passed
  after restoring 2,325 cached files with zero downloads. Guarded builds
  used two Lean threads, a 2 GiB reserve, 12 GiB process-group RSS limit
  and a 30-minute timeout per command.
- **Verification.** Targeted build passed 1,302 jobs and full `lake build`
  passed 2,542. Neither changed module emitted warnings. All 1,163
  audit reports matched their queries, including 12 axiom-free reports.
  Both new declarations use only `propext`, `Classical.choice` and
  `Quot.sound`. The 202-file Lean scan found only the existing explanatory
  `proof_wanted` comment at `PolytimeReduction.lean:43`. Rechecked pins,
  dependency origins, exact HEADs and clean tracked sources after the build.
- **Extra checks.** Stopped a slow combined example run and split the
  checks. `BudgetClient.lean` used the same input for the affine and squared
  bounds, and at 8,727 bits derived `5,653 ≤ T K` on a fitting input for
  `DenseFormulaRename.computableInPolyTime`. `Intervals.lean` bound the
  dictionary once per formula (definitionally equal to dense renaming)
  and checked the actual encoder lengths and squared symbol bound for
  every budget between consecutive lengths at widths 0–128, 255–257
  and 511–513. Both passed. Evidence is in `/workspace/scratch/np-20261230/`.
- **Ending state and next experiment.** No remaining blocker. Verified
  increment ready for an ordinary commit and push on tracking `main`.
  Shared memory records the resulting hash and live comparison.
  For the greatest fitting width `n`, try proving `B ≤ (n+1) w(B)`,
  with `w = natWireSize`. Maximality gives `B ≤ 4 + (n+2) w(n)`.
  For positive widths show `4n ≤ N` by induction on the frame growth,
  then use `Nat.size_shiftLeft` to get `w(n)+4 ≤ w(B)` and
  `natWireSize_le_two_mul_add_one` for the extra frame. Handle width zero
  directly. The square estimate in `CNFPairedUnarySize` would then yield
  `B² ≤ 4 T K · w(B)²`. An arithmetic check of the endpoint inequalities
  passed for widths 0–131,071. This stronger statement remains unproved.

## 2026-12-30 UTC (31 December Sydney) — dense unary renaming and the square of the full budget

- **Start and readiness.** Live `solresol/lean-np-hardness` main matched
  `ca645f2222542edaa93cade8580a97b0e4e54b86`. The clean generated `work`
  branch was 40 commits behind with none ahead. Checked ancestry, worktrees
  and processes, preserved `work` and established tracking `main`. Created
  missing run memory and read the fetched journal. Verified Start, the
  deployed runner, the toolchain, manifest and Lake options against both
  Git revisions. Sourced `runtime/env.sh` and used elan 4.2.4, Lean 4.35.0
  (`eb6cafb7290e`) and Lake 5.0.0-src+eb6cafb. Restored nine exact Git pins
  in this checkout's own `.lake`. All nine Mathlib imports loaded from
  2,325 cached files with no archive downloads. Used the shared runner with
  two Lean threads, 2 GiB disk reserve, 12 GiB group RSS and 30 minutes per
  command. Origins, HEADs and clean tracked sources passed again at the end.
- **Budget proof.** In `CNFPairedClauseSize.lean`,
  `Formula.exists_positivePairedRange_bracketing_budget` exposes the
  successor inequality from the greatest fitting width while retaining a
  caller's minimum. `positivePairedRange_budget_lt_mul_natWireSize` proves
  `B < (n+1)w(B)` for `B ≥ 4` below the next input length, with
  `w = natWireSize`. Width zero uses `B < 7 ≤ w(B)`. For positive widths,
  split at `B < 4n` to avoid an induction on input length. In the other
  case `Nat.size_shiftLeft` gives `w(n)+4 ≤ w(B)`. The spare `4(n+1)` bits
  cover the outer header, next frame and header growth since
  `3 + w(n) + 2 ≤ 4(n+1)`.
- **Output and steps.** In `CNFPairedUnarySize.lean`, shared the parity
  calculation through `pairedUnaryLower`. The new
  `Formula.denseRename_positivePairedRange_unary_length_lower_of_budget`
  gives `B² ≤ 4U w(B)²` in unary symbols. In
  `DenseFormulaRenameRuntimeLowerBound.lean`,
  `DenseFormulaRename.exists_positivePairedRange_steps_lower_in_budget_unshifted`
  gives one input with `N ≤ B < 2N` forcing `B² ≤ 4 T K w(B)²` on all
  dense-renaming TM2s, for actual steps `T` and per-step push bound `K`.
  Added four queries in `Audit.lean` and updated README, roadmap and status.
- **Comparison.** The read-only Coq sibling at `4345c39` preserves repeated
  entries in `SourceAdapter.v` and bounds clause length by term size in
  `CompilerComplexity.v`. Its library's `kSAT.v` distinguishes
  `kCNF_clause_length` from `kCNF_decb_time_bound` at pin
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8` in a separate read-only
  checkout. The binary frame and TM2 step proofs are entirely in Lean.
- **Verification.** Targeted build passed 1,302 jobs and full `lake build`
  passed 2,542. No warnings in changed modules. All 1,167 reports matched
  their queries, 12 axiom-free. Each new result uses only `propext`,
  `Classical.choice` and `Quot.sound`. The 202-file scan found only the
  existing explanatory `proof_wanted` comment at `PolytimeReduction.lean:43`.
  The project proofs passed on the first attempt. The separate client's
  direct arithmetic on the concrete machine hit the 200,000-heartbeat
  limit. Proving the numeric implication on a natural and specializing
  a generic polynomial-time machine afterwards checked `T K ≥ 22,640`
  at 8,727 bits with default limits. Also checked positive steps for all
  budgets from four, retention of minimum width and actual encoder bounds
  over all budget intervals at widths 0–128, 254–257 and 510–513. Logs
  and Lean clients are in `/workspace/scratch/np-20261231/`.
- **Ending state and next experiment.** Verified changes ready for a normal
  commit and push to tracking main. Run memory records the resulting hash
  and live comparison. No proof or build blockers. Next expose the
  `4U + 4` transfer term in `MachineComposition.compositionMachine_outputsInTime`
  through `compositionComputableInPolyTime`. Use the transfer into the
  chain splitter to bound the specific raw exact-three machine's actual
  steps by `B² ≤ T w(B)²` on a fitting paired input.

## 2026-12-31 UTC (1 January 2027 Sydney) — actual transfer time of raw SAT to exact 3-SAT

- **Start and readiness.** Live `solresol/lean-np-hardness` main matched
  `dfefcff7fbf0c4bb1fb9007b1224187c530aca50`. Verified a clean sole worktree
  and no concurrent Lean build. The generated `work` branch was 41 commits
  behind and none ahead. Preserved it and established tracking `main`.
  Created missing run memory and read the fetched log. Verified the Start
  deployment, unchanged pins and Lake options, elan 4.2.4, Lean 4.35.0
  (`eb6cafb7290e`) and Lake 5.0.0-src+eb6cafb. Restored nine exact Git
  dependencies in this checkout's own `.lake`, matching the archive receipt.
  All nine direct Mathlib imports passed from 2,325 cached files without
  downloads. Used the published runner with two Lean threads, 2 GiB disk
  reserve, 12 GiB process-group RSS and a 30-minute command limit.
- **Exact time.** In `MachineCompositionSteps.lean`,
  `MachineRuntime.outputs_steps_eq` uses `Function.iterate_fixed` at
  `none` to show that two canonical runs of one TM2 on the same input
  have the same length. This avoids reducing casts in time witnesses.
  `MachineComposition.compositionComputableInPolyTime_steps` supplies
  the second component's steps explicitly across the alphabet conversion.
  It gives the sum of both component times and exactly `4L + 4` steps for
  the intermediate word of length `L`.
- **Application.** In `RawSATToThreeSATTransfer.lean`, `RawCNF.toExactThree_steps`
  counts five runs and four transfers for any raw word. The tighter outer
  polynomial uses the same TM2 and input as generic composition.
  `toExactThree_unary_transfer_le_steps` gives `4U + 4 ≤ T` for the
  normalized formula's dense unary length `U`.
  `exists_positivePairedRange_toExactThree_steps_lower_in_budget` gives
  `N ≤ B < 2N` and `B² ≤ T · natWireSize(B)²` for each `B ≥ 4`, with
  `T` the actual steps of `RawCNF.toExactThreeComputableInPolyTime`.
  Added root imports and five audit queries. Updated README, roadmap and status.
- **Comparison.** Read the sibling at `4345c39`, including the explicit
  component costs in `CompilerComplexity.v`. Its pinned library at
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8` in a separate read-only checkout
  distinguishes `resSizePoly_composition` from `polyTimeComputable_composition`
  in `PolyTimeComputable.v`. The exact TM2 steps use Lean evidence alone.
- **Verification.** Both new modules passed on the first attempt. The
  targeted build passed 1,520 jobs and full `lake build` passed 2,544.
  No warnings in changed modules. All 1,172 audit reports matched their
  queries, 12 axiom-free. All five new reports use only `propext`,
  `Classical.choice` and `Quot.sound`. The scan of 204 Lean files found
  only the explanatory `proof_wanted` comment at `PolytimeReduction.lean:43`.
  Rechecked pins, origins, revisions and clean tracked dependency sources.
- **Additional checks.** In `Client.lean`, directly unifying width zero
  with the empty clause inside the machine hit the recursion limit.
  Rewriting the clause first passed with default limits. The client proves
  agreement with `toExactThreeOutputsInTime`, at least 90,560 steps on
  a fitting input for 8,727 bits, and transfer lower bounds for widths
  0, 511 and 512. `Encoders.lean` checked 137 widths, 1,853 budgets and
  five raw inputs including malformed words. Evidence is in
  `/workspace/scratch/np-20270101/`.
- **Ending state and next experiment.** Verified for an ordinary commit
  and push to tracking main. Run memory records the resulting hash and
  live comparison. No remaining blocker. At paired width `n`, try proving
  that the splitter's unary output length is `V = 2n² + 26n + 2U + 67`
  by summing each link's two fresh names, doubled source name, three
  polarities and end marker, then adding the five fixed rows. This identity
  and `10U ≤ V` passed the encoder examples but remain unproved. The two
  unary transfers together would give `11 B² ≤ T · natWireSize(B)²`.

## 2027-01-01 UTC (2 January Sydney) — both unary transfers in raw SAT to exact 3-SAT

- **Start and readiness.** Live `solresol/lean-np-hardness` main was
  `e56ecd60b2b1967259f99588bd5dd24c706f2ae8`. The clean generated `work`
  was 42 commits behind and none ahead. Checked ancestry, the sole worktree
  and running processes, preserved `work` and established tracking `main`.
  Created absent run memory and read the fetched journal. Verified the
  Start deployment and unchanged toolchain, manifest and Lake options.
  Sourced `runtime/env.sh` and used elan 4.2.4, Lean 4.35.0 (`eb6cafb7290e`)
  and Lake 5.0.0-src+eb6cafb. Restored the nine manifest commits into
  this checkout's own `.lake` and checked origins, revisions and clean
  tracked sources against the archive receipt. All nine direct Mathlib
  imports passed from 2,325 cached files without archive downloads.
  Used the deployed runner with two Lean threads, 2 GiB disk reserve,
  12 GiB process-group RSS and a 30-minute limit per command.
- **Unary size.** In `CNFChainUnarySize.lean`, `Chain.unary_chain_length`
  counts every link by induction with arbitrary previous fresh index.
  `unary_chainThree_singleton_length` adds the five remaining rows for any
  width-`n` clause. Unary input and output lengths satisfy
  `V = 2n² + 26n + 2U + 67`. For `unary_chainThree_positivePairedRange_length_lower`,
  apply Mathlib's `four_mul_le_sq_add` to the factors of `U−1`. Their sum
  is `n+1`, giving `10U + 22n + 57 ≤ V` without splitting by parity.
- **Steps.** In `RawSATToThreeSATTransfer.lean`, the new
  `RawCNF.toExactThree_unary_transfers_le_steps` charges both transfers
  `4V + 4 + (4U + 4)` to actual halting time `T` for any raw word.
  `positivePairedRange_toExactThree_steps_ge` gives `44U + 88n + 236 ≤ T`.
  `exists_positivePairedRange_toExactThree_steps_lower_in_budget_both_transfers`
  gives `11 B² ≤ T · natWireSize(B)²` on a paired input with `N ≤ B < 2N`
  for every `B ≥ 4` on this sequential machine. Kept both older bounds
  as corollaries. Added root and Audit imports and six axiom queries.
  Updated README, roadmap and theorem status.
- **Comparison.** Read `SourceAdapter.v` and `CompilerComplexity.v` at
  sibling `4345c39`. The separate read-only complexity-library checkout at
  `14b5f413d2fb7adecde79c5451b483f9a1af59a8` counts repeated entries in
  `kSAT.v` and separates output size and time in `PolyTimeComputable.v`.
  The unary and TM2 proofs use Lean evidence alone.
- **Verification.** The size target passed 1,304 jobs and full `lake build`
  passed 2,545. No warnings in changed modules. All 1,178 axiom reports
  matched, 12 axiom-free. Both exact counts use only `propext`, the other
  four new reports add only `Classical.choice` and `Quot.sound`. The scan
  of 205 files found only the prior `proof_wanted` comment at
  `PolytimeReduction.lean:43`. All proofs and clients passed first try.
  `Client.lean` checks the parity gap, empty clause and malformed fallback,
  the 996,155-step guarantee at 8,727 bits and 2,928,832 steps at width
  511. `Encoders.lean` tested 9,331 signed clauses with three fresh bases,
  137 paired widths and 1,853 budgets. Logs and comparison checkout are
  in `/workspace/scratch/np-20270102/`.
- **Ending state and next experiment.** Verified for normal commit and
  push to tracking main. Run memory records the exact hash and live check.
  No blockers. Next use `MachineRuntime.outputs_steps_eq` and
  `toGenMachine_outputsInTime` to identify the splitter's actual steps
  with `ChainMachine.cost`. Try `4 * (renderInstr R i).1.length + 1 ≤
  instrCost R i + 4` per instruction. Together with two job-transfer steps
  per instruction this should give `4V + J + 1 ≤ interpSteps + 2J` for
  job length `J`, before counting the splitter's input and output loops.
