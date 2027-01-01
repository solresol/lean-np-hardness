# Theorem status

The result tables describe the current declarations. The dated audit notes
below preserve historical evidence. The tables give the current results for
SAT verification, Cook--Levin and dense variable renaming.

| Result | Status | Lean declaration or completion criterion |
|---|---|---|
| Semantic many-one reduction | Complete | `LeanNPHardness.ManyOneReduction` |
| Semantic identity reduction | Complete | `ManyOneReduction.refl` |
| Semantic composition | Complete | `ManyOneReduction.comp` |
| Polynomial-time many-one reduction structure | Complete | `LeanNPHardness.PolytimeManyOneReduction` |
| Polynomial-time identity reduction | Complete | `PolytimeManyOneReduction.refl` |
| Composition from an explicit machine witness | Complete | `PolytimeManyOneReduction.compOfWitness` |
| Polynomial-time composition after identity | Complete | `PolytimeManyOneReduction.reflComp` |
| Polynomial-time composition before identity | Complete | `PolytimeManyOneReduction.compRefl` |
| Left-machine combined-stack embedding | Complete | `MachineComposition.liftLeft_step` |
| Right-machine combined-stack embedding | Complete | `MachineComposition.liftRight_step` |
| Finite combined control and middle-alphabet bridge | Complete | `MachineComposition.ControlLabel`, `ControlState`, and `middleAlphabetEquiv` |
| Left-component combined-control simulation | Complete | `MachineComposition.liftLeftControl_step` |
| Right-component combined-control simulation | Complete | `MachineComposition.liftRightControl_step` |
| Left halt-to-transfer control | Complete | `MachineComposition.liftLeftThenTransfer_step` and `liftLeftThenTransfer_step_of_halt` |
| Two-stage transfer control and scratch-stack layout | Complete | `MachineComposition.TransferPhase`, `TransferStackIndex`, `transferLeftStacks_update`, and `transferRightStacks_update` |
| Combined-control scratch-stack simulation | Complete | `MachineComposition.liftScratch_step` |
| Reverse-output transfer iteration | Complete | `MachineComposition.reverseOutput_iteration_nonempty` and `reverseOutput_iteration_empty` |
| Reverse-output whole-list execution | Complete | `MachineComposition.reverseOutput_whole_list` |
| Fill-input transfer iteration | Complete | `MachineComposition.fillInput_iteration_nonempty` and `fillInput_iteration_empty` |
| Fill-input whole-list execution | Complete | `MachineComposition.fillInput_whole_list` |
| Intermediate-output transfer loop | Complete | `MachineComposition.transfer_whole_list` |
| Total scratch-layout program dispatch | Complete | `MachineComposition.compositionProgram` |
| Composed finite machine structure | Complete | `MachineComposition.compositionMachine` and `compositionAux` |
| Component steps under total dispatch | Complete | `MachineComposition.compositionProgram_left_step` and `compositionProgram_right_step` |
| Transfer execution under total dispatch | Complete | `MachineComposition.compositionProgram_transfer_whole_list` |
| First-component repeated execution under total dispatch | Complete | `MachineComposition.compositionProgram_left_run`, `compositionProgram_left_run_to_transfer`, and `compositionProgram_left_evalsTo_transfer` |
| Second-component repeated execution under total dispatch | Complete | `MachineComposition.liftRightThenHalt_stepAux`, `compositionProgram_right_step_preserving_left`, `compositionProgram_right_run`, `compositionProgram_right_evalsTo`, and `compositionProgram_rightEntry_evalsTo` |
| Three-phase exact composition execution | Complete | `MachineComposition.compositionProgram_complete_run` and `compositionProgram_complete_evalsTo` |
| Canonical list-output composition correctness | Complete | `MachineComposition.compositionMachine_outputs` |
| Function-level machine composition correctness | Complete | `MachineComposition.map_outputAlphabet_invFun_middleAlphabetEquiv` and `compositionComputable` |
| Polynomial-time encoded-output length bound | Complete | `MachineRuntime.computableInPolyTime_output_length_le` bounds encoded output length by encoded input length plus the declared time bound times a finite machine push constant. |
| Generic polynomial-time machine composition | Complete | `MachineComposition.compositionComputableInPolyTime` uses the concrete sequential machine, the checked first-output size polynomial, and the exact three-phase runtime. |
| Actual steps of sequential composition | Complete | `MachineRuntime.outputs_steps_eq` proves uniqueness of the step count for canonical halts on a fixed input and machine. `MachineComposition.compositionComputableInPolyTime_steps` gives the sum of both actual component times plus `4L + 4` for `L` intermediate symbols. |
| Closed polynomial-time reduction composition | Complete | `PolytimeManyOneReduction.comp` derives its witness from `compositionComputableInPolyTime`. |
| Tagged finite encoding of pairs | Complete | `PairEncoding.finEncoding` uses disjoint component alphabets; `finEncoding_encode_length` proves exact additive encoded length. |
| Tagged-pair classification pass | Complete | `MachineAdapters.pairSplit_whole_list` consumes an arbitrary tagged list in exactly two steps per symbol plus two exhaustion steps and separates its projections onto private reverse stacks; `pairSplit_finEncoding_whole_list` specializes this to the canonical input/certificate encoding. |
| Tagged-pair order restoration | Complete | `MachineAdapters.pairRestore_whole_list` reverses both private component stacks into ordered stacks in exactly two steps per symbol plus two exhaustion steps per component; `pairRestore_finEncoding_whole_list` recovers the canonical input and certificate encodings. The standalone theorem is now integrated with classification by `pairAdapter_whole_list`. |
| Integrated tagged-pair preprocessing | Complete | `MachineAdapters.pairAdapter_whole_list` runs classification, the phase transition, and order restoration under one finite total dispatcher and one five-stack layout in exactly `4 * source.length + 7` steps; `pairAdapter_finEncoding_whole_list` recovers the canonical input and certificate encodings. |
| Reduction-machine pair-stack embedding | Complete | `MachineAdapters.PairReductionStackIndex` extends the five-stack preprocessing layout with every private reduction stack; `liftReduction_step` simulates one reduction-program step while preserving all preprocessing stacks, including the ordered certificate. |
| Ordered reduction-input transfer | Complete | `MachineAdapters.pairInputTransfer_whole_list` reverses the restored input through the emptied left scratch stack and fills the reduction machine's private input stack through `computer.inputAlphabet.symm` in exactly `4 * input.length + 4` steps, preserving the certificate and all other stacks. |
| Extended-layout pair preprocessing | Complete | `MachineAdapters.liftPairAdapter_whole_list` lifts the complete tagged-pair preprocessing run into `PairReductionStackAlphabet` with the same exact `4 * source.length + 7` cost while preserving every private reduction-machine stack. |
| Total pair-reduction preprocessing and input transfer | Complete | `MachineAdapters.pairReductionProgram` dispatches preprocessing, ordered-input transfer, and reduction-machine control under one finite phase-tagged label/state space; `pairReductionProgram_preprocess_transfer_whole_list` enters the reduction machine's declared `main` label and `initialState` in exactly `4 * source.length + 4 * (PairEncoding.leftSymbols source).length + 13` steps while preserving the ordered right projection. |
| Reduction execution under total pair dispatcher | Complete | `MachineAdapters.pairReductionProgram_machine_step_preserving_adapter`, `pairReductionProgram_machine_run`, and `pairReductionProgram_machine_evalsTo` lift any exact finite reduction-machine execution with the same step count while preserving all five adapter stacks, including the ordered certificate. |
| Standalone reduced-output/certificate reassembly | Complete | `MachineAdapters.pairOutputTransferProgram` extends the working layout with a canonical-output scratch stack and tagged result stack; `pairOutputTransfer_whole_list` empties the private reduction output and ordered certificate and constructs `reduced.map Sum.inl ++ certificate.map Sum.inr` in exactly `4 * reduced.length + 4 * certificate.length + 8` steps. |
| Total reduction-to-output dispatcher | Complete | `MachineAdapters.pairReductionOutputProgram` lifts the existing pair/reduction dispatcher onto `PairOutputStackAlphabet`, preserves the two output-only stacks, redirects a reached reduction halt into `certificateReverseScan` in the same counted step, and exactly lifts finite runs of both component dispatchers. |
| End-to-end pair-left execution | Complete | `MachineAdapters.pairReductionOutputProgram_complete_run` and `pairReductionOutputProgram_complete_evalsTo` compose preprocessing, ordered input transfer, an arbitrary exact reduction-machine run, and canonical output/certificate reassembly with the explicit sum of their exact costs. |
| Canonical pair-left machine output | Complete | `MachineAdapters.pairReductionMachine` and `pairReductionAux` expose the finite machine and canonical alphabets; `pairReductionMachine_initList`, `pairReductionMachine_done_step`, and `pairReductionMachine_outputs` prove canonical list output with all work stacks empty and the initial control state restored. `pairReductionMachine_outputs_steps` proves the exact cost `reductionRun.steps + 8 * source.length + 4 * privateOutput.length + 22`, including the final halt step. |
| Function-level pair-left computation | Complete | `MachineAdapters.pairReductionComputable` specializes the canonical machine to `(a, c) ↦ (f a, c)` under `PairEncoding.finEncoding`; `pairReductionComputable_outputs_steps` preserves the exact reduction step count plus the linear input/output overhead. |
| Polynomial-time pair-left computation | Complete | `MachineAdapters.pairReductionComputableInPolyTime` uses the same checked machine and the explicit `pairReductionTimePolynomial`, evaluating to `T(N) + 8 * N + 4 * S(N) + 22`, where `N` is the full tagged input length, `T` is the reduction time polynomial, and `S` is its checked encoded-output-size polynomial. No certificate-length restriction is assumed. |
| Encoded-input duplication and retained-input computation | Complete | `MachineAdapters.PairDuplication.copy_run`, `right_run`, and `left_run` prove the three exact phases on four finite TM2 stacks. `routine_exits` duplicates any word into left-tagged then right-tagged copies in exactly `6n + 3` steps, preserving an output suffix; `outputsInTime` gives canonical output, empty workspace, reset state, and halt. `computableInPolyTime` packages `a ↦ (a, a)` from any `FinEncoding` into its tagged pair, including empty alphabets. `retainInputComputableInPolyTime` composes this with the checked pair-left adapter to compute `(f a, a)`, polynomial in the original encoded input length. |
| Encoded decision language | Complete | `EncodedLanguage` bundles a predicate with the `FinEncoding` that fixes its input-size measure; `EncodedLanguage.PolytimeReducesTo` specializes the checked reduction relation. |
| P | Complete | `EncodedLanguage.PolytimeDecider` specifies both Boolean outcomes and a `TM2ComputableInPolyTime` witness; `EncodedLanguage.InP` is deterministic polynomial-time decidability. |
| NP | Complete | `EncodedLanguage.PolytimeVerifier` separates soundness, bounded completeness, and the checked polynomial-time verifier; `EncodedLanguage.InNP` existentially quantifies the finitely encoded certificate type, with constructor `PolytimeVerifier.toInNP`. |
| P is contained in NP | Complete | `EncodedLanguage.inP_toInNP` uses `PolytimeDecider.toVerifier`: the decider runs on the input component through the checked pair-left adapter and `MachinePrimitives.BoolPairFirst.computableInPolyTime` projects the Boolean result past the Boolean-string certificate in `bits.length + 2` steps. NP now uses Boolean-string certificates (`EncodedLanguage.certificateEncoding`) with verifier machines total on all paired inputs, as the Cook--Levin tableau requires; earlier text referring to `toUnitVerifier` and `ignoreUnitCertificate` is superseded. It previously reuse the checked decider machine and runtime. |
| P transport along reductions | Complete | `PolytimeDecider.pullback` composes a checked reduction map with the target Boolean decider, preserving both Boolean semantics; `EncodedLanguage.InP.of_reduction` transports deterministic polynomial-time membership backward. |
| NP certificate-bound transport along reductions | Complete | `PolytimeVerifier.pullbackCertificateBound` composes the target certificate polynomial with the reduction machine's checked encoded-output-size polynomial; `pullback_complete` proves that transported completeness certificates satisfy that bound. |
| NP transport along reductions | Complete | `PolytimeVerifier.pullback` composes the checked pair-left machine with the target verifier, transports soundness through reduction correctness, and uses `pullback_complete` for polynomially bounded completeness. `pullback_verify` and `pullback_certificateEncoding` expose the unchanged certificate interface; `EncodedLanguage.InNP.of_reduction` transports verifier-based NP membership backward. |
| NP-hardness and NP-completeness | Complete | `EncodedLanguage.NPHard` universally supplies nonempty checked reductions from encoded NP languages; `EncodedLanguage.NPComplete` pairs hardness with NP membership. `NPHard.of_reduction` transports hardness forward by `PolytimeManyOneReduction.comp`, and `NPComplete.of_reduction` combines that transport with separate target membership. |
| CNF syntax and Boolean evaluation correctness | Complete | `CNF.Literal`, `Clause`, and `Formula` retain all occurrences in lists; `Literal.eval_eq_true`, `Clause.eval_eq_true`, and `Formula.eval_eq_true` prove agreement with independently defined propositional satisfaction. `Formula.satisfiable_iff_exists_eval` characterizes satisfying assignments; empty-formula and empty-clause theorems cover the boundary cases. |
| Semantic SAT and exact k-SAT languages | Complete | `CNF.SAT`, `ExactKSAT`, and `ExactThreeSAT` are predicates over formulas with natural-number variables. `Formula.ExactWidth` counts repeated occurrences; `exactWidth_repeated_triple` proves that three copies of a literal have width three. Exact k-SAT requires positive k, matching the Coq comparison convention. |
| CNF-SAT finite encoding | Complete | `CNF.Literal.ofNat_toNat` checks even/odd polarity packing; `Formula.ofNatLists_toNatLists` and `toNatLists_clause_lengths` preserve nested-list syntax and widths. `Formula.finEncoding` reuses `BinaryNatLists` over `Bool`; `decode_encode` and `encode_injective` establish lossless serialization, and `encode_length` / `finEncoding_encode_length` prove the exact bit measure `encodedSize`. `encodedSAT`, `encodedExactKSAT`, and `encodedExactThreeSAT` bundle the semantic languages with this encoding. |
| Finite SAT certificates and linear bit bound | Complete | `CNF.Formula.eval_congr` restricts evaluation dependence to occurring variables; `assignment_trueVariables` and `eval_trueVariables` prove agreement with the finite list of true occurrences. `Certificate.finEncoding` reuses framed binary natural lists, and `Certificate.verify_sound` proves semantic soundness. `Formula.trueVariables_encode_length_le` bounds certificates by `3 * encodedSize + 1`; `satisfiable_iff_exists_bounded_certificate` gives the bounded finite-witness characterization. Repetitions are retained, and no maximum-variable-index bound is used. |
| NP-completeness under the unary-index encoding | Complete | `UnaryNPComplete.encodedUnarySAT_NPComplete`, `encodedUnaryExactThreeSAT_NPComplete`, and `encodedUnaryMaxCut_NPComplete` combine the unary hardness results with NP membership pulled back along the checked unary-to-binary re-encoding reductions (`EncodedLanguage.InNP.of_reduction`). Unary encodings keep variable and vertex indices polynomial in the input size, which suits downstream constructions whose size depends on the number of variables or vertices. |
| Max-Cut is in NP and NP-complete | Complete | Semantics: `MaxCutVerify.verifyMC` reads two claimed colour bits per edge (missing bits `false`) and accepts when the claims are consistent (`consistent` on claims encoded as literals by `occLit`) and the number of edges with differing claimed colours reaches the threshold; `verifyMC_sound` and `verifyMC_complete` characterize `MaxCutLang` with `2 * |E|` certificate bits. Machine: the binary threshold is converted to unary with saturation at `2|E| + 1` against a unary budget stack (`readLenSat_exits`, `satFold_eq`), so a large binary threshold costs only polynomial time; endpoint codes become colour-tagged entries (`readKeepC_exits`), cut edges are counted in unary, and the shared pairwise check verifies consistency. `vmainMC_exits` runs within `3000 * (n + 1) ^ 3` steps; `polytimeVerifier`, `encodedMaxCut_inNP`, and `encodedMaxCut_NPComplete` package it. |
| Max-Cut is NP-hard | Complete | Language: `MaxCut.MaxCutLang` on edge lists over natural-number vertices (repeated edges and self-loops retained) with a threshold; instances are encoded as CNF formulas (`graphFormula`: one two-literal clause per edge, then `[K]`) under the unary-index (`unaryEncoding`) and binary (`binaryEncoding`) CNF encodings, with checked decoders. Semantics: `MaxCut.gadget` gives each clause a block of fresh odd vertices (occurrence vertices linked to the variable vertex `2v`, two triangles joined by a forcing edge, a pendant edge) with threshold `|E| - 2m`; `sat_iff_maxCut_gadget` proves satisfiability equals reaching the threshold for exact-width-three formulas. Machine: `MaxCutJob.render_job` and `MaxCutMachine.mcMachineR_exits` stream the gadget through the generator's input loop and interpreter within `10⁶ (n + 1)²` steps (`cost_le`). Hardness transfer: `satReduction` composes the chain reduction with the gadget (`MachineComposition.compositionComputableInPolyTime`), giving `encodedUnaryMaxCut_NPHard`; `binaryReduction` re-encodes with the CNF converter, giving `encodedMaxCut_NPHard`. |
| CNF-SAT is in NP and NP-complete | Complete | Semantics: `SatVerify.verifySat` selects one literal per clause by unary certificate bits (`false` skips, `true` selects) and accepts when every clause selects and no two selections are complementary; `verifySat_sound` and `verifySat_complete` characterize `SAT` with certificates of at most twice the binary input length. Machine: per clause the framed binary length is converted to unary by Horner's scheme (`readLen_exits`), then the codes are walked with a selection marker (`select_exits`, `skipRest_exits`); `clauseLoopSat_exits` matches `satWalk`, and the pairwise check is shared with the exact 3-SAT verifier. `vmainSat_exits` runs within `2000 * (n + 1) ^ 3` steps; `polytimeVerifier`, `encodedSAT_inNP`, and `encodedSAT_NPComplete` (with `BinaryConvert.encodedSAT_NPHard`) package it. |
| Exact 3-SAT is in NP | Complete | Semantics: `ExactThreeVerify.verify` reads two certificate bits per clause selecting a literal to make true (missing bits read as `false`) and accepts exactly when every clause has width three and no two selected literals are complementary; `verify_sound` and `verify_complete` characterize `ExactThreeSAT`, with certificates of `2 * F.length` bits, at most twice the binary input length (`witness_length_le`). Machine: `vmain_exits` is the bounded TM2 run on the paired binary input (input split, certificate padding, width check against the frame `11011`, normalized literal entries, pairwise lockstep comparison counting conflicts) to the single output bit `verify (F, w)`; runtime `2000 * (n + 1) ^ 3` (`vCost`). `computableInPolyTime`, `polytimeVerifier`, and `encodedExactThreeSAT_inNP` package it. |
| At-most-three to exact-three SAT semantics and output size | Complete | `CNF.Clause.normalizeThree` pads one/two-literal clauses, replaces an empty clause by contradictory triples, and retains longer clauses. `Formula.eval_normalizeThree` and `satisfiable_normalizeThree` preserve every assignment's evaluation and satisfiability. `exactWidth_normalizeThree` characterizes exact output width by `AtMostWidth 3` on the input. `atMostThreeToExactThree` packages the semantic reduction, with `normalizeThree_encode_length_le` bounding encoded output by `26 * encodedSize + 1`. The TM2 implementation/runtime and arbitrary-width SAT reduction remain pending. |
| Cook--Levin semantic reduction and tableau | Complete | `CookLevin.reduction` is a checked `ManyOneReduction` from any `InNP` language (Boolean-string certificates, `EncodedLanguage.PolytimeVerifier`) to `CNF.SAT`; `CookLevin.accepts_iff_sat` and `CookLevin.tableau_satisfiable_iff` prove correctness. The tableau is built generically: `CNF.Constraint.relationCNF` writes any finite relation as CNF (`eval_relationCNF`), `registerCNF` lifts it to bit-register values, `Tableau.LocalSystem.satisfiable_iff` is the generic fixed-horizon tableau theorem for register-local systems, and `MachineTableau.Params.localSystem` instantiates it for any bundled TM2 machine using `MachineLocality.stepAux_append` (one statement touches only a depth-bounded stack prefix), the finite `symbols` lists, and `MachinePaddedRun` (padded runs versus mathlib's exact runs, with unique halting time). The machine computing the tableau is the row below. |
| Cook--Levin generator machine and unary SAT NP-hardness | Complete | Computational model: mathlib `FinTM2` with `TM2ComputableInPolyTime`; input size is the length of the source encoding. The tableau is written in the unary-index CNF encoding `CNF.Unary.finEncoding` (`decode_encode`). The generator is one routine over the stack family `TableauStacks.GStack` built with the exact-step routine combinators of `Routines` (`seq_exits`, `loop_exits`, `dispatch_exits`, `toMachine_outputsInTime`): `parameterStage_exits` materializes the input length, the certificate bound and the horizon by Horner evaluation in unary (`evalPoly_exits`, `hornerFold_coeffList`); `Instance.emitter_exits` pushes the reversed skeleton job (`Instance.render_skeleton`: the job renders to `encode tableau`) chunk by chunk from the finitely many constant cell templates (`range_P_map_cellTrans`, `range_P_map_initCellDesc`, `range_P_map_finalCellDesc`); `interpret_exits` renders the job; `generator_exits` chains these with the cleanup drains into an exact run from the input alone to the encoded tableau alone in `generatorCost` steps. `Instance.emitter_template` shows the emitter depends only on the verifier machine, so `CookLevin.machine` is one machine for all inputs (`machine_outputsInTime`). Runtime: `Instance.generatorCost_le` bounds the cost by `K * sizeParam ^ 4`, where `sizeParam` is the value of the polynomial `sizePoly` in the input length built from the verifier's certificate bound and time polynomial (register bounds `prefixLE_skeleton`, `interpSteps_skeleton_le`; size bounds `skeleton_length_le`); `CookLevin.cost_le` and `computableInPolyTime` package the machine with `timePoly`. Hardness transfer: `CookLevin.polytimeReduction` is the checked reduction and `CookLevin.encodedUnarySAT_NPHard` proves `encodedUnarySAT.NPHard`. Axioms: `propext`, `Classical.choice`, `Quot.sound` only. |
| SAT to exact 3-SAT semantics | Complete | `CNF.Formula.split` renames variables to even numbers and splits every clause with fresh odd variables (`splitClause`); `splitClause_sound`, `splitClause_complete`, and `Formula.satisfiable_split` prove satisfiability is preserved, `Formula.atMostWidth_split` bounds every output clause by width three, and `Formula.toExactThree` pads with `normalizeThree`. `sat_iff_exactThreeSAT_toExactThree` and `satToExactThree` package the semantic reduction `SAT ≤ ExactThreeSAT`. The encoded-size bound and TM2 runtime remain separate. |
| Unary exact 3-SAT NP-hardness | Complete | Semantics: `CNF.Chain.chainThree` doubles original variables and replaces each clause `l₁ ∨ … ∨ lⱼ` by a chain over fresh odd variables `yₖ` (`¬y₀³`, `y₀ ∨ ¬y₁ ∨ y₀`, `lᵢ ∨ ¬yᵢ₊₁ ∨ yᵢ`, `yⱼ₊₁³`) plus a satisfiable tail; `exactWidth_chainThree` and `satisfiable_chainThree` prove exact width three (repetitions counted) and satisfiability preservation, including empty clauses. Encoding: `ChainJob.render_job` shows the per-symbol interpreter job of `encode F` renders to `encode (chainThree F)`. Machine: `ChainMachine.splitter_exits` is the exact TM2 run (input loop, interpreter, cleanup) from the unary input alone to the unary output alone; runtime `cost_le` bounds it by `10000 * (n + 1) ^ 2` in the input length, giving `computableInPolyTime`. Hardness transfer: `ChainMachine.reduction` and `encodedUnaryExactThreeSAT_NPHard` (from `CookLevin.encodedUnarySAT_NPHard` by `NPHard.of_reduction`). |
| Binary SAT and exact 3-SAT NP-hardness | Complete | Computational model: `FinTM2`, input size the length of the unary-index encoding. `BinaryConvert.conv_exits` is a bounded run of one converter routine from the unary encoding alone to `CNF.Formula.encode F` (`Formula.finEncoding`) alone: it counts the clauses (`countLoop_exits`), emits framed binary naturals by unary halving (`emitNat_exits`, digits checked against mathlib by `bitsOf_eq`), and per clause emits the framed literal count and each code `2v` / `2v + 1` (`clauseLoop_exits`, `litLoop_exits`). Runtime: `convBound_le` bounds it by `10000 * (n + 1) ^ 3`; output size is bounded by `encode_length_le`. `computableInPolyTime` packages the identity re-encoding, and `encodedSAT_NPHard` and `encodedExactThreeSAT_NPHard` follow from the unary results by `NPHard.of_reduction`. |
| Polynomial reductions between binary and unary CNF encodings | Complete | For CNF-SAT, `DenseFormulaRename.satReduction` computes dense variable indices in polynomial time in the binary input bits. For every fixed width, `DenseFormulaRename.exactKReduction` preserves satisfiability, clause lengths and the positive-width guard of exact `k`-SAT. `exactThreeReduction` specializes it to the existing unary exact 3-SAT language. In the reverse direction, `BinaryConvert.satReduction` and `BinaryConvert.exactKReduction` re-encode the input formula in polynomial time in the unary symbol count. |
| Exact 3-SAT is NP-complete | Complete | `ExactThreeVerify.encodedExactThreeSAT_NPComplete` combines `BinaryConvert.encodedExactThreeSAT_NPHard` (Cook--Levin, the chain reduction, and unary-to-binary re-encoding) with `encodedExactThreeSAT_inNP`. |

## Reusable encoding and machine library

Pending full-verifier integration in the component-machine entries below
refers to that earlier implementation route. The complete SAT verifiers use
the separate routine framework, as recorded in the main result table.

| Result | Status | Checked declaration or encoding boundary |
|---|---|---|
| Dense CNF variable renaming: semantics and output size | Complete | `CNF.Formula.denseRename` maps each variable to its index in the deduplicated auxiliary dictionary, retaining every literal and clause occurrence. `satisfiable_denseRename`, `exactWidth_denseRename`, and `CNF.exactKSAT_denseRename` preserve the languages; `mem_vars_denseRename` identifies the support exactly as the dictionary index range, and `denseRename_var_lt_encodedSize` bounds every index by the original binary input length. `denseRename_unary_length_le` bounds the unary output by `n * (n + 1)` symbols for original binary bit length `n`. The standalone runtime appears below under `DenseFormulaRename`. |
| Serialized first-member dictionary lookup | Complete | `MachinePrimitives.FirstMatch.firstMemberComputableInPolyTime` composes `CanonicalQueryMembership` with a three-stack order-restoration and unary-position routine. Input is `(dictionary, membershipList)` under `FramedNatListQueries.finEncoding`, measured by its full serialized bit length; output uses `unaryFinEncodingNat`. `scan_run` takes exactly `m + 1` steps and `routine_exits` exactly `3m + 2` for `m` comparison bits; `outputsInTime` includes canonical cleanup and halting, and generic checked TM2 composition supplies the full polynomial. `firstMember_singleton` gives `List.idxOf`, preserving first-occurrence semantics for repeated entries; `firstMember_singleton_eq_length` characterizes absence and `firstMember_denseIndex` agrees with dense renaming. The canonical computation consumes its input; the separate `DictionaryLookup.preservingComputableInPolyTime` wrapper retains it. `FormulaDictionary` now constructs the dictionary from binary CNF and retains the original formula for the traversal below. |
| Direct natural/dictionary lookup | Complete | `FramedNatLookup.finEncoding` serializes `(query, dictionary)` as the existing `(dictionary, [query])` first-member input. `decode_encode`, `decode_reject_non_singleton`, `decode_encode_append_nonempty`, `encode_injective`, and `encode_length` check the round trip, decoder shape/exhaustion, injectivity, and full bit size. `MachinePrimitives.DictionaryLookup.computableInPolyTime` reuses the identical finite TM2 machine and polynomial to compute `List.idxOf` with unary output. `lookup_eq_length_iff` characterizes absence, `lookup_getElem?` recovers a present query, `lookup_le_encode_length` bounds unary output by input bits, and `lookup_denseIndex` agrees with dense renaming. The encoding decoder checks malformed streams; the machine contract covers canonical encodings. The separate `preservingComputableInPolyTime` wrapper duplicates the one supplied input and returns `(lookup input, input)` under `PairEncoding.finEncoding unaryFinEncodingNat FramedNatLookup.finEncoding`, polynomial in the original input bits. Tagged-pair input conversion is supplied by `DictionaryLookupEncoding`; `FormulaDictionary` supplies formula dictionary preparation with retained source. Updating the retained query and repeated lookup during CNF traversal remain separate. |
| Tagged query/dictionary conversion and lookup | Complete | `MachineAdapters.DictionaryLookupEncoding.scan_run`, `dictionary_run`, `query_run`, and `count_run` check the five-stack conversion phases. `routine_exits` converts arbitrary tagged component words into an outer-framed singleton query followed by the unchanged dictionary in exactly `3q + 2d + 8` steps, preserving an output suffix. `outputsInTime` includes empty workspace, reset control, and halt; `encode_eq` identifies the canonical result with `FramedNatLookup.encode`. `computableInPolyTime` re-encodes the identity from `PairEncoding.finEncoding FramedNat.finEncoding FramedNatList.finEncoding` with polynomial `3X + 8` in original tagged input symbols. `lookupComputableInPolyTime` computes the unary index from that tagged pair; `preservingLookupComputableInPolyTime` also retains the original tagged pair, charging conversion and copying through checked composition. The machine contract is for canonical component encodings, including zero, empty dictionaries, and repetitions; malformed-stream rejection and full dense renaming are not asserted. |
| Tagged Boolean membership with retained input | Complete | `MachineAdapters.TaggedMembership.routine_exits` erases tags while preserving the full bit order, occurrences and an arbitrary output suffix in exactly `4n + 2` steps on three finite TM2 stacks. `outputsInTime` includes empty workspace, reset control and halt; `encode_eq` and `encode_length` identify the serialized `FramedNatListQuery` encoding with unchanged length. `computableInPolyTime` packages identity re-encoding with `4X + 2` from the tagged `FramedNat`/`FramedNatList` pair. `membershipComputableInPolyTime` composes this with canonical Boolean membership; `preservingMembershipComputableInPolyTime` also returns the original tagged pair, with conversion, lookup and copying charged through checked composition in the original tagged input length. `DictionaryConstruction.insert_eq_membership` states the branch contract separately. The linear bound covers conversion only; `DictionaryInsert` supplies conditional insertion. The dictionary fold, full dense renaming and malformed-input rejection remain separate. |
| Framed natural successor and list-count update | Complete | `MachinePrimitives.FramedSucc.prefix_run`, `carry_run`, `copy_run`, `restore_run`, and `length_run` check a four-stack finite TM2. `routine_exits` consumes one frame and emits its successor in exactly `2b + 2b' + 4` steps for old/new payload lengths, preserving arbitrary input/output suffixes and emptying both work stacks. `natural_exits` identifies natural successor, including zero and carry overflow; `listCount_exits` retains all entry frames while emitting the incremented list header separately. `frame_length_le` bounds output growth by two bits. `outputsInTime` includes cleanup, reset and halt; `computableInPolyTime` uses `FramedNat.finEncoding` and polynomial `2X + 4` in full framed input bits. Tagged-pair cons is supplied by `TaggedFramedListCons`; malformed-stream rejection, deduplicated dictionary construction and full dense renaming remain separate. |
| Routine stack extension and framed-list cons kernel | Complete | `Routines.extendStmt_stepAux`, `extend_step`, `extend_run`, and `extend_exits` embed any routine in a disjoint larger stack layout, preserving arbitrary extra contents with unchanged exact cost and finite control. `MachinePrimitives.FramedListCons.count_exits` retains the supplied query while updating the dictionary count; `assemble_exits` performs six order-restoring transfers in exactly `4h + 4b + 4q + 6` steps for new-header/body/query bit lengths. `routine_exits` produces precisely `BinaryNatLists.encodeNatList (x :: xs)` from separately supplied complete query and dictionary encodings, retaining repetitions and emptying every non-output stack. `runSteps_le` bounds the full routine by `6(q + d) + 18` in complete component bit lengths. The query is preloaded in this kernel; `TaggedFramedListCons` supplies tagged-input loading and canonical machine packaging. Malformed-stream rejection and full dense-renaming runtime remain separate. |
| Tagged-input framed-list cons | Complete | `MachineAdapters.TaggedFramedListCons.scan_run` separates arbitrary tag streams in exactly `n + 1` steps into the cons kernel’s count/work stacks, preserving all other contents. `restore_exits` restores the components with two transfers; `load_exits` loads arbitrary component words in exactly `3n + 3` steps with empty workspace. `routine_exits` composes this with the checked cons kernel to emit exactly `BinaryNatLists.encodeNatList (x :: xs)`, retaining repetitions. `runSteps_le` bounds the full run by `9n + 21`; `outputsInTime` includes canonical cleanup, reset and halt. `computableInPolyTime` packages cons from `PairEncoding.finEncoding FramedNat.finEncoding FramedNatList.finEncoding` to `FramedNatList.finEncoding` with polynomial `9X + 21`. The size `n` counts the original tagged input symbols, equal to the sum of complete component bit lengths. Canonical inputs include zero, empty lists and repetitions; malformed-stream rejection, deduplication and full dense renaming remain separate. |
| Conditional insertion and ordered dictionary semantics/size | Complete | `DictionaryConstruction.insert_eq_lookup` connects conditional insertion to the existing lookup sentinel; existing entries are left unchanged. `extend_eq_dedup_append` proves that a tail-first fold into a duplicate-free seed equals `List.dedup` of the concatenation, preserving rightmost-occurrence order. `suffix_extend` retains arbitrary seed contents verbatim, including repetitions, and `extend_sublist` bounds the result by the concatenated input. `build_eq_dedup` / `build_vars` recover the dense-renaming dictionary. `BinaryNatLists.listWireSize_le_of_sublist` charges both the binary count header and retained payload; `build_encode_length_le` proves no framed-size growth, and `Formula.variableDictionary_encode_length_le` bounds the dictionary by `3n + 1` bits in original binary formula length `n`. These executable definitions and proofs supply semantics and size bounds; `DictionaryInsert` separately supplies the insertion TM2 and polynomial runtime. `DictionaryFold` supplies the seeded routine and its runtime; `DictionaryExtend` supplies general seeded function packaging. |
| Polynomial-time conditional dictionary insertion | Complete | `MachineAdapters.DictionaryInsert.KeepDictionary.routine_exits` projects arbitrary tagged component words in exactly `5q + 7d + 6` steps, preserving the full dictionary. `load_exits` strips outer right tags in exactly `4m + 2` steps; `branch_exits` checks true/projection and false/cons. The eight-stack selector's `routine_exits` includes the one-step Boolean dispatch; `runSteps_le` and `outputsInTime` bound it by `13n + 24` in complete nested tagged input length `n = q + d + 1`, including empty workspace, reset and halt. `selectComputableInPolyTime` packages that linear selector. `computableInPolyTime` composes retained-input Boolean membership and selection to compute `DictionaryConstruction.insert` from `PairEncoding.finEncoding FramedNat.finEncoding FramedNatList.finEncoding` to `FramedNatList.finEncoding`, with all phases charged by the checked composition polynomial in the original input size. The linear bound covers selection alone. Zero, empty dictionaries and repeated entries are covered; existing entries are preserved verbatim. `DictionaryFold` supplies seeded folding; `DictionaryExtend` supplies general seeded function packaging. Malformed-stream rejection and full dense renaming remain separate. |
| Intact frame transfer and body-order reversal | Complete | `MachinePrimitives.FrameMove.routine_exits` moves one complete frame in exactly `4b + 4 = 2L + 2` steps for payload/frame lengths `b`/`L`, preserving arbitrary unread-input and output suffixes and emptying both work stacks. `FrameReverse.routine_exits` iterates that same finite routine over an isolated frame body, reversing frame order while preserving every payload bit, repetition, and output suffix. `runSteps_eq` gives exact cost `2B + 3m + 1` in body bits `B` and frame count `m`; `runSteps_le` gives `5B + 1`. `output_length` proves unchanged body length, `natural_body_exits` covers natural-number encodings, and `outputsInTime` includes canonical reset and halt with empty workspace. `DictionaryConstruction.extend_eq_foldl_reverse` independently identifies insertion over the reversed stream with tail-first construction. The reversal input has no list-count header or arbitrary trailing suffix; full-list preparation and reassembly are checked separately in `FramedListReverse`. `DictionaryFold` supplies the seeded insertion loop; `DictionaryExtend` supplies general seeded function packaging. |
| Full framed-list reversal and retained-seed preparation | Complete | `MachinePrimitives.FramedListReverse.splitHeader_exits` separates one intact header while preserving an arbitrary unread suffix and seed in exactly `6H + 4` steps for header bits `H`. `reverseBody_exits` lifts the body reversal without inspecting the retained header or seed. `prepare_exits` starts from a full framed natural list, clears workspace, and leaves its unchanged header and reversed body on separate stacks, with exact cost `6H + 2B + 3m + 5`, bounded by `6n + 5` for full input size `n = H + B`. `assemble_exits` reattaches the header in `4H + 2` steps. `routine_exits` proves the full encoding of `values.reverse` in exactly `10H + 2B + 3m + 7`, preserving arbitrary seed contents and all occurrences. `output_length` proves unchanged encoded size. `outputsInTime` includes empty workspace, reset and final halt; `computableInPolyTime` packages reversal under `FramedNatList.finEncoding` with `10X + 7`. Empty lists, zero and repeated entries are covered. Full-list input must be isolated and well formed; malformed-input rejection and full dense-renaming runtime remain separate; `DictionaryFold` supplies the seeded routine and `DictionaryExtend` its canonical tagged-input packaging. |
| Retained-stream insertion-input adapter | Complete | `MachineAdapters.DictionaryInsertInput.extract_exits` moves one intact frame while retaining the unread stream, header, dictionary and tagged-output suffix. `serialize_exits` tags arbitrary query/dictionary words in original order with exact cost `4q + 4d + 4`; `routine_exits` includes extraction for `6q + 4d + 6` steps in full framed query/dictionary lengths. `natural_head_exits` identifies the result with `DictionaryInsert.pairWord`, with all consumed workspace empty; `runSteps_le` bounds this by `6N + 6` in tagged-pair length `N`. `returnBody_exits` transfers the previously reversed body to the adapter's input stack in `4B + 2` steps. `prepare_exits` starts from the complete source, retains its original header and arbitrary seed, and puts the reversed body on the input stack; `prepareSteps_le` gives `10n + 7` in full source bits. `prepare_head_exits` checks the combined preparation and first last-occurrence query with exact summed cost, retaining every remaining reversed frame and the original header. The separate `DictionaryInsertCall` supplies insertion invocation and result return, and `DictionaryInsertStep` lifts and composes this adapter with that call. `DictionaryFold` supplies repeated folding; `DictionaryExtend` supplies general seeded function packaging. Malformed-input rejection and full dense-renaming runtime remain separate. |
| Retained-stream call to full dictionary insertion | Complete | `Routines.ofMachine_exits` and `ofMachine_extended_exits` convert a bounded canonical machine computation into a routine exit within the same bound, preserving arbitrary caller stacks. `DictionaryInsertCall.load_exits` loads a prepared tagged pair through the actual input-alphabet equivalence in exactly `4N + 2` steps. `invoke_exits` executes the complete supplied insertion machine while retaining unread input and the original header. `returnResult_exits` restores the framed result through its output-alphabet equivalence in exactly `4M + 2` steps and empties every private stack and scratch stack. `routine_exits` sums these costs; `output_length_le` independently proves `M ≤ N + 2`. `bounded_exits` gives `P(N) + 8N + 12`, with `P` the insertion polynomial and `N` the original tagged query/dictionary length. `checked_exits` instantiates the repository's full `DictionaryInsert.computableInPolyTime`, including membership and copying. Empty dictionaries, zero and repetitions are covered. The prepared pair is supplied on its caller stack; `DictionaryInsertStep` supplies the preceding frame extraction/serialization in this layout. `DictionaryFold` supplies the seeded routine; `DictionaryExtend` supplies general seeded function packaging. Malformed-input rejection remains open. |
| Complete insertion step from a framed stream | Complete | `Routines.extendRightStmt_stepAux`, `extendRight_step`, `extendRight_run`, and `extendRight_exits` embed a routine in the right side of a larger stack family, retaining arbitrary left-hand contents with unchanged finite control and exact cost. `DictionaryInsertStep.loadFrame_exits` uses this to lift extraction/serialization, retaining arbitrary private-machine stacks and scratch. `routine_exits` composes that adapter with the complete insertion call and records the exact phase sum; `bounded_exits` gives `P(N) + 14N + 18` TM2 steps in combined framed query/dictionary length `N`. `checked_exits` instantiates the full checked insertion witness. The updated framed dictionary is returned, unread input and the original header are unchanged, and all private stacks and workspace clear. `prepare_exits` lifts full-list preparation at unchanged cost; `prepare_head_exits` then processes the last source occurrence first, retaining every remaining reversed frame and the original count header. Zero, empty dictionaries and repeated values are covered. These are canonical-input routine exit contracts; `DictionaryFold` supplies repeated folding; `DictionaryExtend` supplies general seeded function packaging. Malformed-input rejection remains open. |
| Seeded dictionary folding routine and polynomial bound | Complete | `MachineAdapters.DictionaryFold.routine_exits` iterates the full insertion routine over an isolated frame body, computing stream-order `foldl` while preserving the supplied header and clearing private stacks and scratch. `cost` charges each evolving query/dictionary pair and every loop test. `pair_length_le_budget` and `budget_insert_le` bound all intermediate calls by unread body bits plus current framed dictionary bits plus two header-growth bits per remaining entry; `cost_le` sums the calls. `prepared_exits` composes reversal/preparation and gives exactly `DictionaryConstruction.extend`; `dedup_exits` specializes an encoded empty seed to `List.dedup` in rightmost-occurrence order. `budget_reverse_le` and `prepared_cost_le` bound the complete routine by `n * (Q(3n) + 1) + 10n + 8` for the sum `n` of full source and seed encoded lengths and checked insertion-step polynomial `Q(X) = P(X) + 14X + 18`. `bounded_exits` and `checked_exits` expose the polynomial routine contract, with the latter instantiating the full checked insertion machine. The canonical source and seed are preloaded separately; original header retention is intentional. `DictionaryExtend` supplies general seeded function packaging. Malformed-input rejection remains open. |
| Standalone polynomial-time dictionary construction | Complete | `MachineAdapters.DictionaryBuild.seedRoutine_exits` initializes the one-bit empty-seed encoding in one TM2 step, preserving the input. `cleanup_exits` drains the retained source header in `2H + 1` steps without changing the dictionary. `routine_exits` composes initialization, the complete checked seeded fold and cleanup. `inputSize_empty` and `runSteps_le` bound the total by `F(n + 1) + 2n + 2` in full source bit length `n`, where `F` is the seeded-fold polynomial. `outputsInTime` checks canonical input/output stacks, empty workspace, reset and halt; `computableInPolyTime` computes `DictionaryConstruction.build` under `FramedNatList.finEncoding`. Its established semantics keep rightmost occurrences, including zero and repeated source entries. `DictionaryExtend` supplies general tagged seeded construction. Malformed-stream rejection remains open. |
| Standalone polynomial-time seeded dictionary construction | Complete | `MachineAdapters.DictionaryExtend.scan_run` separates arbitrary tagged words in exactly `n + 1` steps into the empty count/header stacks, preserving every occurrence. `restore_exits` and `load_exits` restore both components with total loading cost `3n + 3`. `pairWord_length` identifies the original tagged input length with full source-plus-seed bits. `routine_exits` composes loading, the checked tail-first fold and header cleanup; `runSteps_le` bounds all phases by `F(n) + 5n + 4`, where `F` is the seeded-fold polynomial. `outputsInTime` includes empty workspace, reset and canonical halt; `computableInPolyTime` computes `(values, seed) ↦ DictionaryConstruction.extend values seed` from `PairEncoding.finEncoding FramedNatList.finEncoding FramedNatList.finEncoding` to `FramedNatList.finEncoding`. Arbitrary seed repetitions are preserved; no duplicate-free hypothesis is required. Malformed-stream rejection remains open. |
| Packed literal to framed variable | Complete | `FramedLiteral.finEncoding` uses the exact packed literal frame from CNF and checks its round trip. `MachinePrimitives.FrameMove.payload_exits` reframes a counted payload in exactly `3b + 3` steps. `LiteralVariable.header_exits` consumes the prefix and conditionally discards one low bit in `b + 2` steps, preserving both suffixes even for positive zero's empty payload. `routine_exits` and `literal_exits` emit exactly the framed variable in `b + 3(b - 1) + 5` steps (natural subtraction), with empty workspace and arbitrary input/output suffixes retained. `runSteps_le` gives `2L + 3` in full consumed literal-frame bits; `output_length_le` proves no encoded-size growth. `outputsInTime` includes canonical reset and halt; `computableInPolyTime` computes `CNF.Literal.var` from `FramedLiteral.finEncoding` to `FramedNat.finEncoding` with polynomial `2X + 3`. Both signs of zero are covered. Each invocation emits one variable frame; `CountedClause` now supplies reverse-order traversal of a complete encoded clause. Full formula traversal and source-order restoration are checked by `CountedFormula` and `OrderedFormula`; malformed-stream rejection remains open. |
| Isolated literal-body variable traversal | Complete | `MachinePrimitives.LiteralBody.routine_exits` iterates the checked single-frame extractor over an isolated frame body, preserving an arbitrary output suffix and emptying input/workspace. `literal_body_exits` identifies the result as the framed variables in reverse literal-occurrence order, retaining repetitions and both signs of zero. `runSteps_eq_sum` gives the exact sum of extraction costs plus one test per frame and the final empty test. `runSteps_le_size_count` bounds it by `2B + 4m + 1` for original body bits `B` and literal count `m`; `runSteps_le` gives `6B + 1`. `literal_output_length_le` proves no output-size growth. `outputsInTime` includes canonical reset and halt. Input is an isolated body without count headers or a trailing input suffix. `OrderedLiteralBody` supplies source-order restoration for isolated input; `CountedLiteralBody` supplies traversal with a preloaded count and retained unread input. `CountedClause` now supplies binary count loading and full-clause consumption. Full formula traversal is checked by `CountedFormula` and source-order restoration by `OrderedFormula`; malformed-input rejection and full dense-renaming runtime remain separate obligations. |
| Ordered literal-body variable traversal | Complete | `MachinePrimitives.OrderedLiteralBody.returnBody_exits` returns an arbitrary output word to input in exactly `4V + 2` steps through the empty count stack, preserving bit order. `routine_exits` composes literal extraction, that transfer and complete-frame reversal on the same four stacks. `literal_body_exits` emits exactly one framed variable per source literal in original occurrence order, including repetitions and both signs of zero. `runSteps_eq` gives extraction cost plus `6V + 3m + 3` for output bits `V` and literal count `m`; `runSteps_le` bounds the whole run by `15B + 4` in original literal-body bits `B`. `output_length_le` and `literal_output_length_le` prove no size growth. `outputsInTime` gives canonical ordered output with empty workspace, reset and halt. Input is an isolated body, with all other stacks initially empty. `CountedLiteralBody` separately supplies reverse-order traversal with a preloaded count and retained unread input. `CountedClause` now supplies binary count loading and full-clause consumption. `OrderedClause` supplies source-order restoration with retained input and output. `CountedFormula` supplies global reverse formula traversal. `OrderedFormula` now supplies global source-order restoration. Standalone body-encoding packaging, malformed-input rejection and full dense-renaming runtime remain separate obligations. |
| Counted literal-body variable traversal with unread input | Complete | `MachinePrimitives.CountedLiteralBody.body_exits` pops one preloaded outer mark and extracts one variable frame on five Boolean stacks. `routine_exits` consumes exactly the supplied count of frames while preserving arbitrary unread input and output suffixes; the empty body takes one count test and consumes no input. `literal_body_exits` emits variables in reverse occurrence order, retaining repetitions and both signs of zero, with payload workspace and the outer count empty. `runSteps_eq` adds one count pop per occurrence to isolated extraction; `runSteps_eq_sum` gives extraction cost plus `2m + 1`. `runSteps_le_size_count` gives `2B + 5m + 1`; `runSteps_le` / `literal_body_exitsLE` give `7B + 1` in consumed body bits, independently of either suffix length. `literal_output_length_le` proves no output growth. This routine assumes a preloaded unary count; `CountHeader` and `CountedClause` now supply binary count loading and full-clause consumption. `OrderedClause` supplies source-order restoration with retained input and output. `CountedFormula` supplies global reverse formula traversal. `OrderedFormula` now supplies global source-order restoration; standalone encoding packaging remains pending. This is a routine exit contract, not a new hardness transfer. |
| Framed binary count loading on Boolean stacks | Complete | `MachinePrimitives.CountHeader.readBits_exits` loads the reversed header payload in exactly `2b + 2` steps, preserving arbitrary unread input and output. `doubleLoop_exits`, `double_exits` and `hornLoop_exits` independently verify unary Horner decoding on the five-stack Boolean layout. `natural_exits` loads `n` unary marks from its canonical framed binary encoding within `b * (5n + 8) + 3` steps, clearing scratch and preserving both suffixes. This numeric-value-dependent bound is not polynomial in header bits alone; no malformed-input rejection is claimed. |
| Full encoded-clause variable traversal with unread input | Complete | `MachinePrimitives.CountedClause.clause_exits` composes header loading with counted body extraction from the exact `BinaryNatLists.encodeNatList (literals.map Literal.toNat)` stream. It preserves arbitrary input/output suffixes and emits every variable frame in reverse occurrence order, including repetitions and both signs of zero; count and scratch stacks finish empty. `count_le_body_length` bounds the numeric count by consumed body bits. `runBound_le` / `clause_exitsLE` give `N * (5N + 15) + 4` in complete original clause bits, independent of either suffix length; `output_length_le` proves no growth. These are routine contracts for canonical clauses. `OrderedClause` supplies source-order restoration with retained input and output. `CountedFormula` supplies global reverse formula traversal. `OrderedFormula` now supplies global source-order restoration. Standalone packaging, malformed-input rejection, full dense renaming and new hardness transfer remain separate. |
| Ordered complete-clause variables with retained suffixes | Complete | `MachinePrimitives.OrderedClause.reverseStacks_update`, `reverseStmt_stepAux`, `reverse_step`, `reverse_run` and `reverseRoutine_exits` check the stack embedding used by `restore_exits`: reversal reads only an isolated buffer, preserves arbitrary caller input and remaining-count contents, and prepends intact frames to caller output with unchanged exact cost. `clause_exits` composes counted-clause extraction into that buffer with reversal, emitting every variable frame in source order, retaining both suffixes and all repetitions, and emptying count/work/buffer stacks. `runBound_eq` charges the previous clause bound plus exactly `2V + 3m + 1` restoration steps in variable-body bits and occurrence count. `runBound_le` / `clause_exitsLE` give `N * (5N + 20) + 5` in complete original clause bits, independent of either suffix length; `output_length_le` proves no growth. These are canonical-input routine contracts. `CountedFormula` supplies global reverse formula traversal. `OrderedFormula` now supplies global source-order restoration. Standalone packaging, malformed-input rejection, full dense renaming and new hardness transfer remain separate. |
| Complete counted-formula variable traversal with retained suffixes | Complete | `MachinePrimitives.CountedFormula.body_exits` pops an independent outer mark and runs complete-clause extraction on six Boolean stacks. `traversal_exits` proves that the accumulator is the global reverse of `Formula.vars`, preserving every occurrence across clause boundaries and arbitrary input/output suffixes; empty clauses consume a mark without emitting frames. `count_le_body_length` bounds the outer count by clause-body bits, including empty clauses. `traversalBound_le` gives `B * (5B + 21) + 1`, including every outer pop/test. `moveCount_exits` isolates the decoded outer count in exactly `2m + 1` steps. `formula_exits` consumes the canonical full `Formula.encode` stream and clears all counters and scratch; `runBound_le` / `formula_exitsLE` bound binary header loading, count transfer and all traversal by `N * (10N + 31) + 5` in complete original formula bits. `formula_output_length_le` separately proves no output growth. Output is a globally reversed variable body; `OrderedFormula` now restores source order. `FormulaVariables` now supplies full framed-list assembly and standalone conversion. Malformed-input rejection, full dense renaming and new hardness transfer remain separate. |
| Ordered complete-formula variables with retained suffixes | Complete | `MachinePrimitives.OrderedFormula.reverseStacks_update`, `reverseStmt_stepAux`, `reverse_step`, `reverse_run` and `reverseRoutine_exits` check the seven-stack embedding used by `restore_exits`: complete-frame reversal reads only an isolated buffer, preserving arbitrary caller input and both independent count stacks with unchanged exact cost. `formula_exits` composes complete counted-formula extraction with that reversal, emitting exactly the framed body of `Formula.vars` in global source order, retaining every occurrence, both suffixes and empty workspace. Empty clauses emit no frames; both signs of zero and repeated variables remain represented. `runBound_eq` adds exactly `2V + 3m + 1` restoration steps to the traversal bound; `vars_length_le` reuses the checked occurrence bound. `runBound_le` / `formula_exitsLE` give `N * (10N + 36) + 6` in original full formula bits, independently of both suffix lengths. `output_length_le` proves no output growth separately. These are canonical-input routine contracts; `FormulaVariables` now supplies the total occurrence-count header and standalone conversion. Malformed-input rejection, full dense renaming and new hardness transfer remain separate. |
| Framed binary count from an isolated mark stack | Complete | `MachinePrimitives.UnaryCount.increment_exits` consumes one mark, increments the isolated framed counter and restores it through two exactly charged transfers. `countLoop_exits` counts arbitrary Boolean markers with every test charged; `emit_exits` prepends the complete header without scanning caller output. `routine_exits` initializes zero, emits exactly `BinaryNatLists.encodeNat marks.length`, retains the arbitrary output suffix and clears workspace. `natural_exits` specializes to replicated unary marks. `header_length_le` bounds output by `2m + 1` bits; `runSteps_le`, `routine_exitsLE` and `outputsInTime` give `m * (12m + 30) + 8` in supplied marks, including initialization, all transfers, cleanup, reset and halt. `computableInPolyTime` computes `List.length` from `RawBoolList.finEncoding` to `FramedNat.finEncoding`. `MarkedFormula` now supplies exact occurrence marks during source-order restoration. `FormulaVariables` now supplies full framed variable-list assembly and standalone conversion. Dense renaming and new hardness transfer remain separate. |
| Source-order formula variables with executable occurrence marks | Complete | `MachinePrimitives.MarkedFormula.moveFrame_exits` moves one intact frame and pushes one unary mark with exact cost `2L + 3`. `restore_exits` loops only over the isolated buffer, preserving arbitrary caller input, both count stacks, output and previous marks. `restoreSteps_eq` charges exactly `2V + 4m + 1` in variable-body bits and occurrences. `formula_exits` consumes the canonical complete formula and emits the source-order body of `Formula.vars` plus exactly `List.replicate formula.vars.length true` on an independent mark stack, clearing all other workspace. Repetitions, empty clauses and both signs of zero survive. `output_lengths_le` separately bounds the body and unary marks by original formula bits `N`; `runBound_le` / `formula_exitsLE` give `N * (10N + 37) + 6`, independent of caller suffix lengths. `FormulaVariables` now supplies binary-header assembly and standalone formula conversion. Malformed-input rejection, full dense renaming and new hardness transfer remain separate. |
| Complete framed formula-variable conversion | Complete | `MachinePrimitives.FormulaVariables.headerStacks_update`, `headerStmt_stepAux`, `header_step`, `header_run` and `headerRoutine_exits` check the six-stack header embedding into the eight-stack extraction layout with unchanged exact runtime. `header_exits` reuses emptied buffer/count/work/inner stacks, preserving arbitrary caller input and unused outer-counter contents. `formula_exits` composes marked extraction and header generation, producing exactly `BinaryNatLists.encodeNatList formula.vars` in source order, preserving every occurrence and both arbitrary suffixes, and clearing workspace. `runBound_le` / `formula_exitsLE` give `N * (22N + 67) + 14` in original formula bits; `output_length_le` separately bounds the full list by `3N + 1` bits. `outputsInTime` includes canonical reset and halt; `computableInPolyTime` computes `Formula.vars` from `CNF.Formula.finEncoding` to `FramedNatList.finEncoding`. Empty clauses, repetitions and both signs of zero are covered. `FormulaDictionary` now composes this conversion with dictionary construction and retains the source. Malformed-input rejection, full dense renaming and new hardness transfer remain separate. |
| Polynomial-time formula dictionary with retained source | Complete | `MachineAdapters.FormulaDictionary.computableInPolyTime` composes complete formula-variable extraction with `DictionaryBuild.computableInPolyTime`; `DictionaryConstruction.build_vars` identifies the result with `Formula.variableDictionary`. `prepare` returns the dictionary and exact original formula under `outputEncoding`, a tagged pair of `FramedNatList.finEncoding` and `CNF.Formula.finEncoding`. `prepare_formula` retains every literal and clause, including repetitions; `prepare_dictionary_nodup` concerns only the auxiliary dictionary, and `lookup_prepare` agrees with `denseIndex`. `prepare_encode_length_le` separately gives `4N + 1` tagged output symbols for original formula bit length `N`. `preservingComputableInPolyTime` uses checked duplication, pair-left computation and sequential composition, charging copying, intermediate transfers, cleanup and canonical halt polynomially in the original input length. The counted clause-list traversal below reuses this dictionary. The standalone machine below uses this preparation step. |
| Polynomial-time literal lookup with retained source and context | Complete | `MachineAdapters.LiteralDictionary.computableInPolyTime` composes packed-literal variable extraction, pair-left dictionary retention and tagged lookup. Input uses `PairEncoding.finEncoding FramedLiteral.finEncoding FramedNatList.finEncoding`; output uses `unaryFinEncodingNat` with first-occurrence semantics and dictionary length as the absence sentinel. `preservingComputableInPolyTime` retains the exact literal, including polarity, and all dictionary entries; `withContextComputableInPolyTime` also retains independently encoded caller data. Checked composition and pair-adapter polynomials charge copying, conversion, loading, return transfers, cleanup and halting in the full original tagged input length. `lookup_le_encode_length`, `retain_encode_length_le` and `withContext_encode_length_le` separately bound unary output by `N` and retained output by `2N`. `retained_rename` gives semantic sign-preserving reconstruction; `lookup_denseIndex` and `lookup_lt_dictionary_length` connect to formula dictionaries. Canonical tagged inputs include zero, empty dictionaries and repetitions. The following row covers unary literal emission. |
| Polynomial-time dictionary renaming to unary literal symbols | Complete | `CNF.Unary.literalEncoding` encodes one literal as its sign and marks. `MachineAdapters.LiteralRename.outputsInTime` emits these symbols in exactly `W + 1` TM2 steps for the retained lookup wire of length `W`; `assembly_steps_le` bounds this pass by `2N + 1` in the original tagged input length. `assembleComputableInPolyTime` packages assembly, and `computableInPolyTime` composes it with preserving lookup from one packed literal and its framed dictionary. `withContextComputableInPolyTime` carries a separate caller component. `encode_length` and `encode_length_le` give exactly `lookup + 1 ≤ N` output symbols. `rename_dense` identifies the result on a formula dictionary. The stream caller is checked below. |
| Renaming one packed literal from a retained stream | Complete | `LiteralRenameStep.load_exits` loads the tagged private input in exactly `6F + 4D + 6` steps for the packed frame and framed dictionary bit lengths `F, D`. `routine_exits` charges the checked rename call and another `2R + 1` steps for its `R` output symbols. `literal_exits` preserves the complete dictionary and arbitrary unread suffix, clears workspace, and appends the unary literal to a reverse-stored prefix within `P(F+D) + 8(F+D) + 7` steps, where `P` is the renamer's time polynomial. `clause_head_exits` preserves every unread literal occurrence and identifies the extended prefix with dense renaming on the formula dictionary. The counted body is covered by the following routine. |
| Dense unary renaming of a counted clause body | Complete | `ClauseRename.clause_exits` consumes one canonical packed frame per preloaded count mark and appends the exact unary clause to the reverse-stored prefix. The framed dictionary and arbitrary unread bits survive, and the workspace and count finish empty. `dense_clause_exits` specializes to the formula dictionary. The bound is `N * (Q(N) + 2) + 2` for the literal-step polynomial `Q` and total clause-body and dictionary bits `N`. `empty_exits` charges exactly two steps for the final count test and terminator push. The complete framed clause uses this body in the following result. |
| Dense unary renaming of a complete binary clause | Complete | `FramedClauseRename.header_exits` reads the binary count directly into the literal loop's counter. `StackMap.exits` preserves exact runtime under this stack wiring. `FramedClauseRename.clause_exits` consumes the whole canonical clause and appends its unary renaming to the reverse-stored prefix, preserving the framed dictionary and arbitrary unread bits. `dense_clause_exits` specializes to the formula dictionary. The bound is `N * (5N + 8) + 3 + C(N)` for full clause and dictionary bit length `N` and counted-body polynomial `C`. `empty_exits` consumes the one-bit zero header and emits a terminator in exactly five steps. The counted clause-list traversal below reuses this routine. |
| Dense unary renaming of a counted list of framed clauses | Complete | `ClauseListRename.clauses_exits` appends the unary renaming to a reverse-stored prefix using a supplied dictionary and one preloaded count mark per clause. `dense_clauses_exits` identifies the word as the encoding of `formula.denseRename`. The dictionary and unread input survive. For total body and dictionary bit length `N` and framed-clause polynomial `P`, the bound is `N * (P(N) + 2) + 1`. `empty_exits` takes one step and `empty_clauses_exits` takes exactly `7k + 1` for `k` empty clauses. The complete-formula routine below supplies these count marks. |
| Dense unary renaming from a binary formula header | Complete | `FramedFormulaRename.header_exits` loads the canonical outer count directly into the traversal counter. `formula_exits` consumes the complete formula and appends its unary renaming to a reverse-stored prefix, preserving the dictionary and unread suffix. For complete formula and dictionary bit length `N`, the bound is `N * (5N + 8) + 3 + T(N)` for the clause-list polynomial `T`. With the formula's dictionary already in place, `dense_formula_exits` uses `4B + 1` for `N` in the original formula bit length `B`. `empty_exits` consumes the zero header in exactly four steps and leaves the output intact. The ordered routine below consumes this reverse buffer. |
| Source-order dense unary renaming with retained dictionary | Complete | `OrderedFormulaRename.restore_exits` empties the reverse buffer and prepends its logical word to the caller’s output in exactly `2L + 1` steps for `L` symbols. `formula_exits` composes this with framed renaming for any supplied dictionary. `dense_formula_exits` emits the formula’s dense unary encoding in source order, retaining the dictionary and both suffixes. For original formula bit length `B` and framed traversal polynomial `P`, the bound is `P(4B + 1) + 2B(B + 1) + 1`. `empty_exits` takes exactly five steps. The tagged loader below supplies both inputs. |
| Tagged dictionary/formula loading and ordered renaming | Complete | `TaggedFormulaRename.load_exits` loads arbitrary left and right bit words onto the dictionary and formula stacks in source order in exactly `3N + 3` steps for their combined length `N`. `prepared_load_exits` specializes to the actual preparation wire. `formula_exits` charges loading, traversal and unary restoration with an arbitrary supplied dictionary. `dense_formula_exits` retains the formula dictionary and prepends the dense unary word to a caller suffix, adding at most `12B + 6` steps to ordered traversal in original formula bit length `B`. The standalone machine below drains the retained dictionary. |
| Standalone polynomial-time dense CNF renaming | Complete | `DenseFormulaRename.cleanup_exits` drains the dictionary in exactly `2D + 1` steps for `D` framed bits. For any supplied pair of length `N`, `output_length_le` bounds unary output by `N(N + 1)`, including the absence sentinel. `routine_exits` and `outputsInTime` give canonical output and halt within `P(N) + 2N(N + 1) + 5N + 5`, where `P` is the framed traversal polynomial. `pairComputableInPolyTime` packages that machine. `computableInPolyTime` composes it with dictionary preparation to compute `Formula.denseRename` from `CNF.Formula.finEncoding` to `CNF.Unary.finEncoding` in polynomial time in the original binary input length. |
| Binary natural/list/nested-list encoding | Complete | `BinaryNatLists.finEncoding`, `decode_encode`, and `encode_length`; raw encodings in `RawNatEncoding`. |
| Strict decoding of one raw binary natural frame | Complete | `BinaryNatLists.decodeCanonicalNatPrefix_eq_some_iff` identifies the returned value and exact unread suffix. `decodeCanonicalNatPrefix_eq_none_iff` characterizes rejection on all bitstreams. `canonicalPayload_iff` proves the final-bit check, and `decodeCanonicalNatPrefix_rest_length_lt` proves strict progress even for zero. |
| Finite TM2 recognition of a raw natural-frame prefix | Complete | `MachinePrimitives.CanonicalNatFrame.raw_exits` proves agreement with the strict decoder on all bitstrings, including the unread suffix of every complete frame. The routine pushes its verdict and empties the count stack in exactly `2h + 2` steps for `h` leading ones. `steps_le` bounds this by `2N + 2` for input length `N`. `frame_exits` and `natural_exits` give the exact cost on framed payloads and canonical naturals. |
| Retaining a canonical count header on raw input | Complete | `MachinePrimitives.CanonicalCountHeader.raw_exits` keeps the accepted count in most-significant-first binary order and erases tentative digits on rejection. Every complete frame leaves its exact suffix. With `h` leading ones, acceptance takes `2h + 4` TM2 steps and rejection takes `3h + 5`, including cleanup. `steps_le` bounds both by `3N + 5` in raw input bits. |
| Bounding a raw count by the unread body length | Complete | `BinaryNatLists.decodeBoundedCountPrefix_eq_some_iff` characterizes a canonical header for `n` followed by at least `n` bits. The seven-stack TM2 routine `CountFits.checkBody_exits` restores the body on both exits. `CountFits.raw_exits` includes header validation, retains the count digits only on success, and preserves caller output below the verdict. `steps_le` gives a bound of `N * (6N + 22) + 16` in the complete raw word length. |
| Strict decoding of a counted natural-list prefix | Complete | `BinaryNatLists.decodeCanonicalNatListPrefix_eq_some_iff` identifies exactly `encodeNatList xs ++ rest`, preserving occurrence order and the unread suffix. Its rejection and strict-progress theorems cover arbitrary bits. `decodeCountedBody_of_length_lt` rejects oversized counts before reading entries. `decodeCountedBody_eq_some_iff` also applies to any strict reader for nonempty entry encodings. |
| Finite TM2 recognition of a counted natural-list prefix | Complete | `CountedNatEntries.raw_exits` checks a preloaded count of `n` frames in at most `2B + 7n + 4` steps for `B` body bits, clearing the remaining marks at the first malformed frame. `fromDigits_exits` includes expansion of a validated count. `CanonicalNatList.raw_exits` runs the bounded header and entry loop on arbitrary raw words in at most `N * (11N + 37) + 22` steps. `inspect_eq_decode` identifies success and its exact unread suffix with the strict list decoder. |
| Finite TM2 recognition of a nested-list body with preloaded row count | Complete | `CanonicalRowBody.inspect_eq_true_iff` and `inspect_eq_decode` identify success and exact unread suffix with the counted row decoder, including empty and repeated rows. `raw_exits` checks `n` requested rows on `B` body bits in at most `n * (B * (11B + 37) + 25) + 6` steps. Failure preserves the first bad row's suffix and clears every work stack. `bounded_exits` gives the cubic body-length bound when `n ≤ B`. |
| Strict recognition of complete binary CNF words | Complete | `CNF.Formula.decodeCanonical_eq_some_iff` proves that the strict decoder returns `some F` exactly on `F.encode`. Its `_eq_none_iff` theorem identifies all rejected words. The nested-list prefix reader preserves the exact suffix, and `Literal.toNat_ofNat` accounts for every packed natural. |
| Finite TM2 recognition of complete binary CNF words | Complete | `CanonicalCNF.prefix_exits` validates the binary row count and runs the nested-list prefix checker. `inspect_eq_decode` characterizes its successful suffix. `raw_exits` tests that suffix for exhaustion and returns a verdict within `N * (N * (11N + 48) + 53) + 25` steps on arbitrary `N`-bit inputs. `accepts_iff` identifies success with the image of the formula encoder. Unread bits on rejection are available to the caller. |
| Polynomial-time decidability of canonical binary CNF words | Complete | `CanonicalCNF.inspect_suffix` covers both verdicts. `cleanup_exits` drains the unread suffix in exactly `2L + 1` steps. `outputsInTime` gives canonical halt with a singleton Boolean output within `N * (N * (11N + 48) + 55) + 26` steps for every raw word of length `N`. `computableInPolyTime` packages the machine and `language_inP` proves membership in P for the image of the CNF encoder. |
| Total raw-bit adapter to typed binary CNF | Complete | `RawCNF.toFormula_encode` recovers each original formula. `toFormula_of_malformed` returns `[[]]` and `not_satisfiable_of_malformed` proves rejection. `satisfiable_iff` characterizes all raw SAT yes-instances. `encode_toFormula` identifies the output bits. `outputsInTime` and `computableInPolyTime` give a finite TM2 with bound `N * (N * (11N + 48) + 61) + 31` on every raw word of length `N`, including the saved copy and cleanup. |
| Raw binary SAT and exact 3-SAT are NP-complete | Complete | `RawCNF.wordLanguage` accepts exactly the canonical encodings of typed yes-instances. `satToTyped` and `exactKToTyped` normalize arbitrary words in cubic time. `satToRaw` and `exactKToRaw` use the one-step `encodeComputableInPolyTime`. The exact-width reductions retain the positive-width guard and count repeated literals. `rawSAT_NPComplete` and `rawExactThreeSAT_NPComplete` transport typed hardness and verifier membership. All eleven new audits use only `propext`, `Classical.choice`, and `Quot.sound`. |
| Explicit raw SAT to raw exact 3-SAT reduction | Complete | `RawCNF.satToExactThree` computes the canonical bits of the dense-renamed chain splitter on every normalized input. `toExactThree_spec` identifies the decoded output and proves exact width three. `toExactThree_correct` proves the membership equivalence. `toExactThree_of_malformed` identifies the fixed output on malformed words. For an input of `N` bits, `normalized_length_le` bounds the first transfer by `N + 4` bits, and `toExactThreeOutputsInTime` bounds the entire TM2 run by `toExactThreeTimePolynomial.eval N`. All nine new audits report only `propext`, `Classical.choice` and `Quot.sound`. |
| Binary output size of the explicit raw reduction | Complete | For a formula with `L` literal occurrences and `C` clauses, `Chain.chainThree_length` gives exactly `L + 3C + 2` output clauses. `Chain.chainThree_dense_var_le` bounds their variable indices after dense renaming by `2L + 4C + 3`. For every raw word of length `N`, `RawCNF.toExactThree_length_le` bounds output length by `2 · bits(K) + 1 + K · (8 + 6 · bits(4K + 1))` with `K = max(5, 3N + 2)`. The five axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. |
| Worst-case binary output size of the explicit raw reduction | Complete | `Formula.encode_replicate_empty_length` counts one bit per empty clause plus the outer count frame. `RawCNF.toExactThree_replicate_empty_length_ge` bounds the emitted bits from any suffix of empty-clause blocks. For every budget `N ≥ 13`, `RawCNF.exists_replicate_empty_toExactThree_length_ge` gives a canonical input of at most `N` bits with at least `N · (2 · bits(N) + 1)` output bits. All three axiom reports use `propext`, `Classical.choice` and `Quot.sound`. |
| Worst-case TM2 steps for the explicit raw reduction | Complete | For every budget `N ≥ 13`, `RawCNF.exists_replicate_empty_toExactThree_steps_ge` supplies one canonical word of length at most `N` on which every finite TM2 computing `toExactThree` satisfies `steps · machinePushBound ≥ 2 · N · bits(N)`. Here `steps` counts the actual halting run. `RawCNF.exists_replicate_empty_toExactThree_steps_gt_affine` rules out every affine step bound in the original word length. These results and `MachineRuntime.outputs_output_length_le` use only `propext`, `Classical.choice` and `Quot.sound`. |
| TM2 step lower bound on satisfiable raw SAT inputs | Complete | For every budget `N ≥ 13`, `RawCNF.exists_replicate_positiveUnit_toExactThree_steps_ge` supplies a canonical raw SAT yes-instance of at most `N` bits. Every finite TM2 computing this word map on it satisfies `steps · machinePushBound ≥ 2 · N · bits(N)`. The witness repeats a positive unit clause on variable zero. `exists_replicate_positiveUnit_toExactThree_length_ge` gives the output-size bound separately, and `exists_replicate_positiveUnit_toExactThree_steps_gt_affine` rules out affine step bounds even on this family. All seven new declarations audited for this result use only `propext`, `Classical.choice` and `Quot.sound`. |
| TM2 step lower bound within one satisfiable clause | Complete | For every budget `N ≥ 7`, `RawCNF.exists_singleton_replicate_positive_toExactThree_steps_ge` gives a single clause of repeated positive zero literals that fits the budget and forces `steps · machinePushBound ≥ 2 · N · bits(N)` on every finite TM2 computing this word map. Seven bits is the minimum for this nonempty family. `exists_singleton_replicate_positive_toExactThree_length_ge` proves the separate output bound `N · (2 · bits(N) + 1)`, and `exists_singleton_replicate_positive_toExactThree_steps_gt_affine` rules out affine runtime on this family. The eight new audits use only `propext`, `Classical.choice` and `Quot.sound`. |
| Linear raw output size for one consecutive positive clause | Complete | `Formula.denseRename_positiveRange` fixes the single clause on variables `0, …, n−1`. For its canonical input of `L` bits, `RawCNF.toExactThree_positiveRange_length_overhead` gives at most `3L + 21n + 7 · natWireSize(n) + 126` output bits. `toExactThree_positiveRange_length_le` gives a factor of 25 at positive widths and `toExactThree_positiveRange_length_le_all` gives 35 including width zero. The width-one (7 → 169 bits) and width-zero (4 → 139 bits) cases make these the smallest possible integer factors. The eight audits use only `propext`, `Classical.choice` and `Quot.sound`. TM2 runtime on this family remains a separate question. |
| Linear raw output size for one clause on distinct variables | Complete | For any source order and either sign, `Formula.denseRename_vars_singleton_of_nodup` identifies dense names with positions and `Formula.encode_positiveRange_length_le_singleton` gives the minimum input length at fixed width. `RawCNF.toExactThree_distinct_length_eq` gives the positive range's output length plus exactly two bits when the first literal is negative. `toExactThree_distinct_length_le` and `toExactThree_distinct_length_le_all` give the sharp integer factors 25 for nonempty clauses and 35 including width zero, measured in original input bits. Restricted-family TM2 runtime remains open. All six new audit reports use only standard axioms. |
| Minimum canonical input length for a single clause with at most two occurrences per name | Complete | At fixed width `n`, `Formula.encode_positivePairedRange_length_le_singleton` proves the minimum is attained by the all-positive names `0, 0, 1, 1, …` truncated to `n`. Both signs count toward the cap. `Clause.length_positivePairedRange` and `Clause.count_vars_positivePairedRange_le_two` verify the witness, and `Formula.encode_positivePairedRange_length` counts both headers and all packed frames. All four declarations build and pass the standard-axiom audit. The output-length bound for this family remains open. |
| Fresh frame sizes in the links of one clause with at most two occurrences per name | Complete | `Chain.chain_encodedSize_from_position` counts every link header, doubled literal and fresh pair exactly, including suffixes. For width `n` and original literal payload `P`, `Chain.freshPairSize_sum_le_of_count_le_two` bounds the fresh frames by `2P + 16n`. `Chain.chain_rename_encodedSize_le_of_count_le_two` includes all link headers and retains the exact doubled, renamed literal cost. The full build passed, and all five new audits use only `propext`, `Classical.choice` and `Quot.sound`. |
| Doubled dense literal frames in one clause with at most two occurrences per name | Complete | At width `n` and original packed literal payload `P`, `Chain.doubledDenseFrameSum_le_of_count_le_two` bounds these source frames by `P + 6n` bits. It applies to the singleton formula’s dictionary in any source order and counts both signs together. `Clause.pairedFrameSum_le_of_count_le_two` supplies the original payload comparison. With the fresh frames and headers, the link rows occupy at most `3P + 27n` bits. Both new declarations passed the full build and use only `propext`, `Classical.choice` and `Quot.sound`. |
| Complete raw exact-three output for one clause with at most two occurrences per name | Complete | `Chain.encode_chainThree_singleton_length` gives the exact outer count and five non-link rows at every width `n`. `Chain.singletonFramingSize_le` bounds their combined length by `10 * natWireSize n + 135`. `RawCNF.toExactThree_length_le_of_count_le_two` adds the link budget in original payload bits. For original input length `N`, `toExactThree_count_le_two_length_le` gives `25N` at positive width and `toExactThree_count_le_two_length_le_all` gives `35N` at every width. Counts include both signs. The full build passed 2,540 jobs. All five axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. Whether a different machine can compute this map in linear time on the restricted family remains open. |
| Unary intermediate size on the paired positive range | Complete | `Formula.variableDictionary_positivePairedRange` identifies the consecutive dictionary, and `denseRename_positivePairedRange` fixes every literal. `denseRename_positivePairedRange_unary_length` gives exactly `m(m+1)+1` symbols at width `2m` and `(m+1)²+1` at width `2m+1`. With `N` original binary bits and `U` intermediate symbols, `denseRename_positivePairedRange_unary_length_lower` gives `(N−3)² ≤ 4U · natWireSize(N)²`. |
| Actual steps for dense unary renaming on the paired positive range | Complete | `MachineRuntime.outputs_output_length_le_of_ne` charges every output symbol to actual steps when the output stack starts separate from input. The two input and four output symbols force separate stacks for every machine computing this map. `DenseFormulaRename.unary_length_le_steps_mul_pushBound` gives `U ≤ T K` on every formula. On the paired range, `positivePairedRange_steps_ge` charges the exact width-dependent symbol count, and `positivePairedRange_steps_lower_of_input_length` gives `(N−3)² ≤ 4 T K · natWireSize(N)²`. Here `T` counts halting steps and `K` bounds pushes per step. |
| Affine step bounds for materializing the paired unary intermediate | Complete | For every fixed finite TM2 computing dense renaming, `DenseFormulaRename.positivePairedRange_steps_gt_affine_of_width` proves that its actual time exceeds `aN+b` on every paired width `n ≥ 2 · 4^(6aK+bK+2)`, where `N` is the binary input length and `K` is the per-step push bound. `Formula.positivePairedRange_unary_length_gt_affine_of_width` proves the corresponding output-size threshold. The earlier even-width existence theorems follow at the threshold itself. |
| Coverage of binary input budgets by paired positive clauses | Complete | `Formula.exists_positivePairedRange_length_in_budget` gives a width with canonical binary length `N ≤ B < 2N` for every budget `B ≥ 4`. `Formula.exists_positivePairedRange_length_in_budget_of_width` preserves any prescribed minimum width that fits. `Formula.encode_positivePairedRange_succ_length` gives the exact cost of adding the next literal and changing the width header. `Formula.encode_positivePairedRange_succ_length_le` bounds the increase by `natWireSize n + 2` bits. |
| Dense unary renaming time in a supplied binary budget | Complete | For a fixed dense-renaming TM2 with push bound `K`, let `n₀ = 2 · 4^(6(2a)K + bK + 2)`. Once the binary encoding of the paired clause at width `n₀` fits, `DenseFormulaRename.exists_positivePairedRange_steps_gt_affine_in_budget` gives a paired input with `N ≤ B < 2N` and actual halting time `T > aB+b`. The threshold includes equality and allows zero slope and intercept. |
| Squared step bound for dense unary renaming at every budget from four bits | Complete | `DenseFormulaRename.positivePairedRange_steps_lower_of_budget` proves `(B−6)² ≤ 16 T K · natWireSize(B)²` for any paired input with `N ≤ B < 2N`. For every `B ≥ 4`, `exists_positivePairedRange_steps_lower_in_budget` gives one such input for all finite TM2s computing the map. The halting time `T` and push bound `K` depend on the machine. Natural subtraction gives zero on the left for `4 ≤ B ≤ 6`. |
| Full budget squared for dense unary renaming | Complete | For each `B ≥ 4`, `DenseFormulaRename.exists_positivePairedRange_steps_lower_in_budget_unshifted` gives one paired input with `N ≤ B < 2N` forcing `B² ≤ 4 T K · natWireSize(B)²` on every finite TM2 computing the map. `Formula.exists_positivePairedRange_bracketing_budget` retains the fact that width `n+1` exceeds the budget. Then `Formula.positivePairedRange_budget_lt_mul_natWireSize` gives `B < (n+1) · natWireSize(B)`, and `Formula.denseRename_positivePairedRange_unary_length_lower_of_budget` gives `B² ≤ 4U · natWireSize(B)²` for the unary output length `U`. |
| Actual steps of the sequential raw SAT to exact 3-SAT machine | Complete | `RawCNF.toExactThree_steps` counts all five runs and four transfers on arbitrary raw words. `toExactThree_unary_transfer_le_steps` gives `4U + 4 ≤ T` for the dense unary size `U` of the normalized formula. For every `B ≥ 4`, `exists_positivePairedRange_toExactThree_steps_lower_in_budget` gives a paired input of length `N ≤ B < 2N` with `B² ≤ T · natWireSize(B)²`. Here `T` is the actual step count of `RawCNF.toExactThreeComputableInPolyTime`. The full build passed 2,544 jobs. All five new audit reports use only `propext`, `Classical.choice` and `Quot.sound`. |
| Unary output of the chain splitter | Complete | `Chain.unary_chain_length` counts the links starting at any fresh index. For a single clause of width `n` and unary size `U`, `unary_chainThree_singleton_length` gives exactly `V = 2n² + 26n + 2U + 67` symbols including the five remaining rows. `unary_chainThree_positivePairedRange_length_lower` gives `10U + 22n + 57 ≤ V` on the densely renamed paired range. |
| Both unary transfers in the sequential raw machine | Complete | `RawCNF.toExactThree_unary_transfers_le_steps` gives `4V + 4 + (4U + 4) ≤ T` for every raw word after normalization. On paired inputs `positivePairedRange_toExactThree_steps_ge` gives `44U + 88n + 236 ≤ T`. For every `B ≥ 4`, `exists_positivePairedRange_toExactThree_steps_lower_in_budget_both_transfers` gives a paired input of length `N ≤ B < 2N` with `11 B² ≤ T · natWireSize(B)²` for the actual steps of `RawCNF.toExactThreeComputableInPolyTime`. |
| Framing and raw-field conversion | Complete | `MachinePrimitives.framedNatComputableInPolyTime`, `framedNatListComputableInPolyTime`, `unframedNatListsComputableInPolyTime`, and `sourceOrderRawFieldsComputableInPolyTime`. |
| Binary arithmetic | Complete | `MachinePrimitives.binarySuccComputableInPolyTime`, `binaryPredComputableInPolyTime`, `binaryLEComputableInPolyTime`, and `binaryAddComputableInPolyTime`; the latter two use `BinaryNatPair.finEncoding`. |
| Separate-stack binary equality kernel | Complete | `MachinePrimitives.BinaryEquality.computer` is a finite three-stack TM2 machine. `scan_run` and `whole_list` prove exact execution in `max left.length right.length + 1` steps, exhausting both input words, preserving the output suffix, and restoring initial control. `natural_run` specializes to canonical `Computability.encodeNat`; `evalsToInTime` and `natural_evalsToInTime` bound runtime by the sum of supplied bit lengths plus one. Complete encoded-certificate traversal is checked in `CertificateMembership`; serialized query loading is checked in `SerializedMembership`; full verifier integration remains pending. |
| Binary equality with query restoration | Complete | `MachinePrimitives.PreservingBinaryEquality.computer` has four Boolean stacks and finite scan/restore control. `scan_run` saves the reversed query; `restore_run` restores its order. `whole_list` preserves the query, consumes the candidate, empties scratch, and pushes equality above the unchanged output suffix in exactly `max q c + q + 2` steps for supplied bit lengths `q` and `c`. `evalsToInTime` bounds this by `2q + c + 2`; `natural_run` and `natural_evalsToInTime` specialize to canonical binary naturals. Complete encoded-certificate traversal is checked in `CertificateMembership`; serialized query loading is checked in `SerializedMembership`; verifier integration remains pending. |
| Counted-row representation and payload extraction | Complete | `CountedNatRows.rowPayloadFinEncoding`, `rowFields_injective`, and `MachinePrimitives.countedRowPayloadStructuredComputableInPolyTime`; empty rows remain distinct. |
| Ordered extraction of one binary frame | Complete | `MachinePrimitives.FrameExtraction.computer` has five Boolean stacks and finite prefix/payload/restore control. `prefix_run`, `payload_run`, and `restore_run` give exact phase invariants; `whole_frame` extracts `BinaryNatLists.frame bits ++ suffix` in exactly `3 * bits.length + 3` steps, preserving the query, input suffix, and candidate suffix, emptying both work stacks, and resetting control. `evalsToInTime` bounds runtime by twice the consumed frame length plus one; `natural_run` and `natural_evalsToInTime` load the canonical unframed natural encoding. The contract assumes a complete frame; `CertificateStep` integrates comparison and decrement, and `CertificateMembershipLoop` supplies the preloaded-count loop; header integration is checked in `CertificateMembership`, and serialized query loading in `SerializedMembership`; the verifier remains pending. |
| Query-preserving comparison of one framed candidate | Complete | `MachinePrimitives.FrameComparison.computer` combines extraction and equality on six Boolean stacks. `extract_stepAux`, `compare_stepAux`, `extract_run`, and `compare_run` preserve exact component costs. `whole_frame` consumes one complete frame and emits equality while preserving the query, unread input, and output suffix, emptying candidate/scratch/count, and resetting control in exactly `3c + max(q, c) + q + 5` steps. `evalsToInTime` bounds this by `2q + 2f + 3`, for query/payload/frame bit lengths `q`/`c`/`f`; `natural_run` and `natural_evalsToInTime` specialize to canonical naturals. `CertificateStep` now integrates comparison and count decrement; the preloaded-count loop is checked in `CertificateMembershipLoop` and header integration in `CertificateMembership`; serialized query loading is checked in `SerializedMembership`; the verifier remains pending. |
| Retained certificate-list count and zero test | Complete | `MachinePrimitives.CertificateCount.computer` lifts extraction to seven Boolean stacks, directing the header to a dedicated `remaining` stack. `extract_stepAux` and `extract_run` preserve the private candidate/output stacks and exact costs. `whole_frame` loads the header; `check_step` peeks without consuming it; `checked_frame` and `natural_run` reach the correct zero/nonzero continuation in exactly `3b + 4` steps for binary count length `b`. `list_run` preserves all framed elements and trailing input. `natural_evalsToInTime` gives bound `2h + 2` in framed-header bits; `list_evalsToInTime` gives `2N + 2` in full certificate bits. Work stacks empty and control resets. The continuation halt is not counted; canonical complete headers are assumed. `CertificateMembership` now connects the header to traversal; malformed-input rejection remains pending. |
| Framed comparison with retained certificate count | Complete | `MachinePrimitives.CertificateComparison.computer` reuses the seven-stack `CertificateCount.Stack` layout. `compare_stepAux` and `compare_run` preserve arbitrary `remaining` contents with unchanged exact cost. `whole_frame` consumes one frame, restores the query, preserves the count and input/output suffixes, and empties candidate/scratch/count in exactly `3c + max(q, c) + q + 5` steps. `evalsToInTime` gives bound `2q + 2f + 3` in query/payload/frame bit lengths; `natural_run` and `natural_evalsToInTime` specialize to canonical naturals. `list_head_run` preserves every later certificate frame and the original count. Execution ends at a live continuation before its halt. `CertificateStep` connects comparison to in-place decrement and `CertificateMembershipStep` adds Boolean accumulation; the preloaded-count loop is checked in `CertificateMembershipLoop`; `CertificateMembership` supplies header dispatch and accumulator initialization. |
| Certificate-count predecessor into a separate stack | Complete | `MachinePrimitives.CertificatePredecessor.computer` reuses the seven-stack certificate layout. `pred_stepAux` and `pred_run` preserve arbitrary input/query/count/output contents with unchanged component step count. `whole_word` consumes `remaining`, empties scratch, and writes `binaryPredBits` onto `candidate`; `evalsToInTime` bounds the run by `2b + 3` for count bit length `b`. `natural_evalsToInTime` gives saturated predecessor including zero and one; `list_tail_evalsToInTime` produces the tail length after one element, preserving all unread frames. The final continuation halt is excluded. `CertificateDecrement` now connects this execution to ordered transfer for in-place decrement; `CertificateMembership` supplies header-to-traversal integration. |
| Ordered certificate-count result transfer | Complete | `MachinePrimitives.CertificateCountTransfer.computer` reuses the seven-stack layout. `reverse_run`, `restore_run`, and `whole_word` transfer candidate through scratch onto remaining in original order in exactly `2p + 2` steps for `p` candidate bits, preserving arbitrary input/query/count/output contents and the remaining-stack suffix. Candidate and scratch finish empty and control resets at a live continuation before its halt. `predecessor_evalsToInTime` and `natural_predecessor_evalsToInTime` bound transfer of an already computed predecessor by `2b + 2` in original count bit length `b`, using the now-public `MachinePrimitives.binaryPredBits_length_le`. `CertificateDecrement` now connects predecessor execution and transfer under one dispatcher; `CertificateMembership` supplies header-to-traversal integration. |
| In-place retained certificate-count decrement | Complete | `MachinePrimitives.CertificateDecrement.computer` combines predecessor and ordered transfer under finite control on the same seven stacks. `pred_stepAux` / `pred_run` and `transfer_stepAux` / `transfer_run` preserve component costs; `predecessor_run` enters transfer in the predecessor's final step. `whole_word` returns `binaryPredBits` to `remaining` in the exact predecessor witness's steps plus `2p + 2` for result length `p`. `evalsToInTime` bounds the total by `4b + 5` for original count length `b`. Input/query/count/output survive unchanged; candidate/scratch empty and control resets at a live continuation before its halt. `natural_evalsToInTime` covers saturated predecessor including zero and one; `list_tail_evalsToInTime` retains the tail count and all unread frames, including repetitions. `CertificateStep` supplies comparison/decrement integration and `CertificateMembershipStep` adds Boolean accumulation; the preloaded-count loop is checked in `CertificateMembershipLoop`; `CertificateMembership` supplies header dispatch and accumulator initialization. |
| Certificate comparison and in-place count decrement | Complete | `MachinePrimitives.CertificateStep.computer` combines framed comparison and decrement under finite control on the same seven stacks. `compare_stepAux` / `compare_run` and `decrement_stepAux` / `decrement_run` preserve exact component costs; `comparison_run` enters decrement in the final comparison step. `whole_frame` proves exact summed execution; `evalsToInTime` bounds the total by `2q + 2f + 4b + 8` for query, consumed-frame, and original count bit lengths. Equality is pushed onto output, query and unread suffixes survive, and all three work stacks finish empty. `natural_evalsToInTime` handles canonical naturals and saturated decrement; `list_head_evalsToInTime` preserves all later frames, including repetitions, and restores the exact tail count. The final continuation halt is excluded. `CertificateMembershipStep` now adds Boolean accumulation; `CertificateMembership` supplies header dispatch; malformed-input handling and full verifier integration remain pending. |
| Certificate membership accumulation step | Complete | `MachinePrimitives.CertificateMembershipStep.computer` connects comparison/decrement to a Boolean output accumulator on the same seven stacks. `accumulate_stepAux` and `accumulate_step` replace the leading equality and accumulator bits by their OR in one TM2 step, preserving all other stacks and the output suffix. `lift_stepAux` / `lift_run` preserve exact component costs while replacing a reached halt with accumulation. `comparison_decrement_run` and `whole_frame` prove the connected execution; `evalsToInTime` bounds it by `2q + 2f + 4b + 9` for query/frame/original-count bit lengths. `natural_evalsToInTime` handles canonical naturals and saturated decrement; `list_head_evalsToInTime` restores the exact tail count and retains every later frame, including duplicates. `accumulated_eq_true_iff` identifies the output as equality or a prior match. Work stacks empty and control resets at a live continuation; its halt is excluded. `CertificateMembershipLoop` now connects count-controlled repetition; `CertificateMembership` supplies header dispatch; malformed-input rejection and the full verifier remain pending. |
| Count-controlled certificate membership traversal | Complete | `MachinePrimitives.CertificateMembershipLoop.computer` repeats the membership step on seven stacks under finite control. `lift_stepAux` / `lift_run` preserve component costs; `check_step` peeks without consuming count, and `return_step` counts the jump back. `entry_run` restores the exact tail count; `whole_list` consumes the complete canonical body, including repetitions, returning membership OR the prior accumulator while preserving the query and arbitrary input/output suffixes and emptying count/work stacks. `runSteps` records exact costs; `runSteps_le` / `evalsToInTime` give `n * (2q + 4b + 11) + 2F + 1` for entry count, query bits, initial count bits, and framed body bits. `count_bits_mono` bounds all tail counts; `runSteps_le_bit_bound` gives `F * (2q + 4F + 11) + 2F + 1`. `result_eq_true_iff` gives separate Boolean semantics. The canonical count, query, and accumulator are preloaded, and the final continuation halt is excluded. `CertificateMembership` now supplies header dispatch and accumulator initialization; malformed-input rejection and the full verifier remain pending. |
| Membership from a complete encoded certificate | Complete | `MachinePrimitives.CertificateMembership.computer` connects framed header extraction and the membership loop on seven stacks. `header_stepAux` / `header_run` initialize false and enter the loop in the extractor's final counted step; `loop_stepAux` / `loop_run` preserve exact loop costs. `header_whole_frame` loads the retained count in exactly `3b + 3` steps, including initialization. `whole_list` consumes the full `BinaryNatLists.encodeNatList` certificate, including repetitions, emits precisely membership, preserves query and input/output suffixes, empties count/work stacks, and resets control. Exact `runSteps` is header cost plus loop cost; `runSteps_le_bit_bound` / `evalsToInTime` give `N * (2q + 4N + 16) + 4` in query/full-certificate bits. `result_eq_true_iff` states separate Boolean semantics. Query is preloaded, canonical complete encodings are assumed, and the final continuation halt is excluded. Serialized query loading is checked in `SerializedMembership`; malformed-input rejection, serialized literal/formula evaluation, and the full verifier remain pending. |
| Membership from a serialized query and certificate | Complete | `MachinePrimitives.SerializedMembership.computer` loads a leading framed query and enters the certificate-membership machine on the same seven stacks. `query_stepAux` / `query_run` and `membership_stepAux` / `membership_run` retain exact component costs. `query_whole_frame` loads the query in original order in exactly `3q + 3` steps, preserving the following input and private stacks. `whole_input` consumes `encodeInput query xs`, including all repeated entries, emits membership, retains query and arbitrary input/output suffixes, empties count/work stacks, and resets control. Exact `runSteps` is query extraction plus certificate membership; `runSteps_le_bit_bound` / `evalsToInTime` give `M * (4M + 19) + 7` in complete serialized input bits `M`. `result_eq_true_iff` states separate Boolean semantics. Canonical complete encodings are assumed and the final continuation halt is excluded. Query cleanup and canonical halting output are checked in `CanonicalMembership`; function-level packaging is checked in `MembershipComputable`; malformed-input rejection and the full verifier remain pending. |
| Canonical halting membership output | Complete | `MachinePrimitives.CanonicalMembership.computer` connects serialized membership to query cleanup on the same seven stacks. `lift_stepAux` / `lift_run` retain component costs; `cleanup_entry_step` counts the one-step transition. `cleanup_run` drains any query in exactly `q + 1` steps, preserving all six other stacks, resetting control, and halting. `whole_input` gives exact combined execution with input/output suffix preservation. `initList_eq_cfg` / `haltList_eq_cfg` identify canonical configurations; `outputsInTime` proves `TM2OutputsInTime` membership with all non-output stacks empty and bound `M * (4M + 20) + 9` in complete serialized input bits, including cleanup and final halt. Zero queries, empty certificates, and repetitions are covered. Function-level packaging is checked in `MembershipComputable`; malformed-input rejection and the full verifier remain pending. |
| Polynomial-time membership function | Complete | `FramedNatListQuery.finEncoding` supplies the framed Boolean encoding of `Nat × List Nat`; `decodePrefix_encode_append`, `decode_encode`, and `encode_length` check parsing and the full additive bit measure. `decode_encode_append_nonempty` rejects trailing data at the decoder level. `CanonicalMembership.membership_eq_true_iff` and `membership_eq_false_iff` state the two Boolean outcomes separately. `timePolynomial_eval` evaluates `X * (4 * X + 20) + 9`; `computableInPolyTime` packages the existing canonical seven-stack machine under this input encoding and mathlib Boolean output. Repetitions, zero queries, and empty certificates are covered. This is a canonical-encoding machine contract, not malformed-stream rejection or a complete SAT verifier. |
| Ordered Boolean copying with source restoration | Complete | `MachinePrimitives.BooleanCopy.computer` has three Boolean stacks and finite reverse/restore control. `reverse_run`, `restore_run`, and `whole_word` restore an arbitrary source word and prepend an ordered copy to the supplied target suffix in exactly `2n + 2` steps for source bit length `n`. Scratch finishes empty and control resets at a live continuation before its halt. `evalsToInTime` gives the same linear bound; `certificate_run` and `certificate_evalsToInTime` copy the complete framed natural-list certificate, retaining its header and repetitions. The source must already occupy its own stack; `PreservingMembership` now connects one copy and membership run, while `QueryMembershipLoop` supplies repeated-query dispatch and `SerializedQueryMembership` supplies dedicated-stack loading. |
| Membership with a retained complete certificate | Complete | `MachinePrimitives.PreservingMembership.computer` connects copying and membership on eight Boolean stacks. `copy_stepAux` / `copy_run` and `membership_stepAux` / `membership_run` preserve exact component costs and private data. `copy_whole_word` restores backup while copying onto input; `membership_entry_step` counts the transition. `whole_list` emits membership while retaining the full framed certificate, query, and input/output suffixes, emptying all count/work stacks, and resetting control. Exact cost is `2N + 3 + CertificateMembership.runSteps`; `runSteps_le_bit_bound` / `evalsToInTime` give `N * (2q + 4N + 18) + 7` for full certificate bits `N` and raw query bits `q`. Empty certificates, zero queries, and repetitions are covered. Query and backup are preloaded; the final live continuation halt is excluded. `QueryMembershipLoop` supplies repeated-query dispatch; canonical full-verifier output remains separate. |
| Framed membership with reusable query workspace | Complete | `MachinePrimitives.ReusableMembership.computer` connects framed query extraction, certificate-preserving membership, and query cleanup on eight Boolean stacks. `query_stepAux` / `query_run` preserve private stacks including backup; `membership_stepAux` / `membership_run` retain component costs and redirect halt to cleanup. `query_whole_frame` loads the query in exactly `3q + 3` steps; `cleanup_entry_step` counts the transition; `cleanup_run` drains it in exactly `q + 1` steps while preserving all other stacks. `whole_query` emits membership, retains the full certificate and arbitrary unread input/output suffixes, empties query/count/work stacks, and resets control at a live `done` label. Exact `runSteps` is query extraction plus preserved membership plus `q + 2`; `runSteps_le_bit_bound` / `evalsToInTime` give `N * (2q + 4N + 18) + 4q + 12` in raw query/full-certificate bits. `result_eq_true_iff` states separate Boolean semantics. Zero queries, empty certificates, and repetitions are covered. `SerializedQueryMembership` supplies backup loading; the full verifier remains pending; `QueryMembershipLoop` supplies repeated-query dispatch; the final continuation halt is excluded. |
| Literal evaluation with reusable certificate | Complete | `MachinePrimitives.LiteralEvaluation.computer` retains a supplied polarity through framed lookup on eight Boolean stacks. `lift_stepAux` / `lift_run` preserve exact component costs; `sign_stepAux` / `sign_step` apply conditional negation and reset control in one step, changing only output. `whole_query` and `whole_literal` preserve the full certificate and arbitrary input/output suffixes, empty query/count/work stacks, and emit the value of `CNF.Literal.eval` under `Certificate.assignment`. `result_eq_eval` / `result_eq_true_iff` state independent Boolean semantics. Exact cost is `ReusableMembership.runSteps + 1`; `runSteps_le_bit_bound` / `literal_evalsToInTime` give `N * (2q + 4N + 18) + 4q + 13` in raw variable/full-certificate bits. Polarity and backup are supplied; parsing the encoded literal, clause aggregation, exact-width checking, full verifier integration, and the final continuation halt are outside this contract. |
| Packed literal frame loading | Complete | `MachinePrimitives.PackedLiteral.computer` extracts one complete packed-literal frame and splits its low bit on five Boolean stacks. `head_encode_toNat` / `tail_encode_toNat` recover the polarity and canonical raw variable, including positive zero's empty payload. `lift_stepAux` / `lift_run` retain extraction costs; `split_step` counts the one-step pop. `whole_frame` / `whole_literal` preserve arbitrary unread input and query contents and empty scratch/count, with candidate initially empty and finally holding the raw variable. Exact cost is `3b + 4` for packed payload bits `b`; `literal_evalsToInTime` bounds it by `2L + 2` for the full literal frame length `L`. `PackedLiteralEvaluation` supplies injection and combined evaluation. The final live continuation halt and full verifier remain separate obligations. |
| Packed literal evaluation with reusable certificate | Complete | `MachinePrimitives.PackedLiteralEvaluation.computer` connects packed loading directly to raw-variable lookup, query cleanup, and conditional negation on eight Boolean stacks. `ReusableMembership.whole_raw_query` / `LiteralEvaluation.whole_raw_query` expose the checked entry after extraction. `loader_stepAux` / `loader_run` preserve private stacks; `evaluation_stepAux` / `evaluation_run` preserve exact component costs. `loader_whole_literal` retains arbitrary remaining-count/candidate/output/backup data; `evaluation_entry_step` counts the polarity transfer. `whole_literal` consumes the actual framed code and returns `CNF.Literal.eval` under `Certificate.assignment`, preserving the complete certificate and input/output suffixes and emptying query/count/workspace. Exact `runSteps` is `3b + q + PreservingMembership.runSteps + 8`; `runSteps_le_frame_bound` / `literal_evalsToInTime` give `N * (2L + 4N + 18) + 2L + 13` in complete literal-frame/certificate bits. Both signs, zero, empty certificates, and repetitions are covered. `ClauseEvaluationStep` supplies one disjunctive accumulation step. Backup is preloaded; the final live continuation halt, repeated clause traversal, exact-width checking, and the full verifier remain separate. |
| One packed-literal clause accumulation step | Complete | `MachinePrimitives.ClauseEvaluationStep.computer` wraps packed evaluation on the same eight Boolean stacks. `accumulate_stepAux` / `accumulate_step` OR two leading output bits in one counted step, preserving all other stacks and resetting control. `lift_stepAux` / `lift_run` retain exact evaluation costs; `whole_literal` consumes the literal frame, preserves the complete certificate and arbitrary input/output suffixes, and clears workspace. `accumulated_eq_true_iff` gives independent satisfaction semantics; `accumulated_eq_clause_append` / `whole_literal_append` identify the result as the value of the processed clause with this literal appended, retaining occurrences. Exact `runSteps` is `PackedLiteralEvaluation.runSteps + 1`; `runSteps_le_frame_bound` / `literal_evalsToInTime` give `N * (2L + 4N + 18) + 2L + 14` in complete literal-frame/certificate bits. Backup and accumulator are preloaded; `ClauseLiteral` supplies independent outer literal-count preservation. Final live continuation halt, repeated clause traversal, exact-width checking, and full verifier remain separate. |
| Packed-literal accumulation preserving an outer literal count | Complete | `MachinePrimitives.ClauseLiteral.computer` embeds the eight-stack accumulation machine on nine Boolean stacks. `lift_stepAux`, `lift_step`, and `lift_run` retain arbitrary outer contents with exactly the component cost, including reached halts. `whole_literal` preserves the full certificate, outer word, and both suffixes while emptying inner count/query/workspace. `clause_head` consumes the head literal frame and retains all unread frames and the original literal count; `clause_head_append` identifies the updated processed-prefix value without removing repeated occurrences. `runSteps_le_frame_bound` / `literal_evalsToInTime` retain `N * (2L + 4N + 18) + 2L + 14` in full literal-frame/certificate bits, independent of outer contents. Certificate, accumulator, and outer count are preloaded; outer decrement, repeated clause traversal, header loading, exact-width checking, and full verifier remain pending. The final live continuation halt is excluded. |
| Framed membership preserving an outer query count | Complete | `MachinePrimitives.QueryMembership.computer` adds a ninth Boolean stack independent of certificate traversal. `lift_stepAux`, `lift_step`, and `lift_run` preserve arbitrary outer contents with the exact original cost, including reached halts. `whole_query` retains the full certificate, outer count, and input/output suffixes while clearing lookup query/count/work stacks at a live continuation. `list_head` preserves all unread query frames, including repetitions, and the original list count. `runSteps_le_bit_bound` / `evalsToInTime` retain `N * (2q + 4N + 18) + 4q + 12` for raw query/full-certificate bit lengths; the bound is independent of the outer word. `QueryMembershipStep` now supplies outer decrement; `EncodedQueryMembership` supplies count loading; `SerializedQueryMembership` supplies certificate loading; the full verifier remains pending; `QueryMembershipLoop` supplies repeated-query dispatch. |
| Framed membership and outer query-count decrement | Complete | `MachinePrimitives.QueryMembershipStep.computer` connects lookup and outer decrement on nine Boolean stacks under finite control. `lookup_stepAux` / `lookup_run` and `decrement_stepAux` / `decrement_run` retain component costs; decrement preserves arbitrary inner count and backup contents. `lookup_whole_query`, `decrement_entry_step`, and `decrement_whole_word` isolate the phases and the one-step transition. `whole_query` proves their exact summed execution, emitting membership and retaining backup and input/output suffixes with query/count/work stacks empty. `list_head` restores the exact tail count while preserving repeated query and certificate occurrences. `runSteps_le_bit_bound`, `evalsToInTime`, and `list_head_evalsToInTime` give `N * (2q + 4N + 18) + 4q + 4b + 18` for raw query/full-certificate/outer-count bit lengths. `QueryMembershipLoop` supplies count-controlled repetition; `EncodedQueryMembership` supplies count loading; `SerializedQueryMembership` supplies certificate loading; the full verifier remains pending; the final live continuation halt is excluded. |
| Count-controlled reusable membership queries | Complete | `MachinePrimitives.QueryMembershipLoop.computer` repeats lookup and outer decrement under finite control on nine Boolean stacks. `lift_stepAux` / `lift_run` retain component costs; `check_step` peeks without consuming the outer count, and `entry_run` includes the return jump and restores the exact tail count. `whole_list` consumes the complete canonical query body, preserves the complete certificate and arbitrary input/output suffixes, emits one membership bit per occurrence in reverse query order, and empties all count/workspace stacks. `results_cons` and `results_length` record output order and multiplicity separately. Exact `runSteps` counts every peek and return; `runSteps_le` gives a uniform body-budget bound, and `runSteps_le_bit_bound` / `evalsToInTime` give `Q * (N * (2Q + 4N + 18) + 8Q + 20) + 1` in framed query-body/full-certificate bits `Q`/`N`. Count and certificate are preloaded; `EncodedQueryMembership` supplies header loading. `SerializedQueryMembership` supplies backup loading; the full SAT verifier remains pending. The final live continuation halt is excluded. |
| Membership from a complete encoded query list | Complete | `MachinePrimitives.EncodedQueryMembership.computer` loads the outer header and enters the repeated-query loop under one finite nine-stack dispatcher. `header_stepAux` / `header_run` preserve private data including backup and the independent inner count; `loop_stepAux` / `loop_run` retain exact component costs. `header_whole_frame` includes loop entry in the exact `3b + 3` extraction cost. `whole_list` consumes the full canonical query encoding, preserves the certificate and arbitrary input/output suffixes, emits one membership bit per occurrence in reverse query order, and empties count/workspace stacks. Exact `runSteps` sums header extraction and loop execution; `runSteps_le_bit_bound` / `evalsToInTime` give `M * (N * (2M + 4N + 18) + 8M + 23) + 4` in full framed query-list/certificate bits `M`/`N`. The certificate remains preloaded; `SerializedQueryMembership` supplies its loading. The full SAT verifier remains pending. The final live continuation halt is excluded. |
| Repeated membership from serialized certificate and queries | Complete | `MachinePrimitives.SerializedQueryMembership.computer` loads the complete certificate from a leading outer frame, then processes the complete query-list encoding on nine Boolean stacks. `certificate_stepAux` / `certificate_run` preserve query, output, both counts, and candidate; `membership_stepAux` / `membership_run` retain exact component costs. `certificate_whole_frame` includes dispatcher entry in exactly `3N + 3` steps for certificate bits `N`. `encodeInput_length` gives `2N + 1 + M` for full certificate/query-list lengths `N`/`M`. `whole_input` starts with empty backup/count/workspace, consumes both serialized components including repetitions, retains the loaded certificate and arbitrary input/output suffixes, emits membership bits in reverse query order, and clears count/workspace. `runSteps` records exact summed execution; `runSteps_le_bit_bound` / `evalsToInTime` give `S * (S * (2S + 18) + 8S + 26) + 7` in complete serialized bits `S`. The final live continuation halt is excluded; `CanonicalQueryMembership` supplies backup cleanup and canonical halting output. Malformed-input rejection and the full SAT verifier remain pending. |
| Canonical halting output for repeated membership queries | Complete | `MachinePrimitives.CanonicalQueryMembership.computer` connects serialized repeated membership to backup cleanup on the same nine Boolean stacks. `lift_stepAux` / `lift_run` preserve component costs; `cleanup_entry_step` counts the one-step transition. `cleanup_run` drains any backup in exactly `N + 1` steps while retaining all eight other stacks, resetting control, and halting. `whole_input` proves exact combined execution and input/output suffix preservation. `initList_eq_cfg` / `haltList_eq_cfg` identify canonical configurations; `outputsInTime` gives `TM2OutputsInTime` with all non-output stacks empty and bound `S * (S * (2S + 18) + 8S + 27) + 9` in complete serialized input bits, including cleanup and final halt. Output contains one membership bit per query occurrence in reverse order; empty lists, zero, and repetitions are covered. Function-level encoding/witness packaging is checked in `QueryMembershipComputable`; malformed-input rejection and the full SAT verifier remain pending. |
| Polynomial-time repeated-membership function | Complete | `FramedNatListQueries.finEncoding` matches the serialized `(queries, certificate) : List Nat × List Nat` input. `decodePrefix_encode_append`, `decode_encode`, `encode_injective`, and `decode_encode_append_nonempty` prove prefix parsing, the round trip, injectivity, and decoder suffix rejection. `encode_length` gives `2N + 1 + M` in full certificate/query-list bits. `CanonicalQueryMembership.membershipResults_reverse` and `membershipResults_length` give reverse-order semantics and one output bit per occurrence. `CanonicalQueryMembership.computableInPolyTime` packages the existing nine-stack machine with `RawBoolList.finEncoding` and polynomial `X * (X * (2 * X + 18) + 8 * X + 27) + 9`, including cleanup and final halting. This is the serialized encoding, not automatically the verifier's tagged pair encoding; that conversion, serialized literal/formula evaluation, exact-width checking, and malformed-stream machine rejection remain pending. |
| Boolean aggregation | Complete | `MachinePrimitives.allFalseComputableInPolyTime`, linear in the complete Boolean stream length. |
| Generic pair exchange and right-component computation | Complete | `PairExchange.outputsInTime`, `PairExchange.computableInPolyTime`, and `MachineAdapters.pairRightComputableInPolyTime`; finite alphabets can differ or be empty, with exchange bound `4s+6`. |

The bounded number-theory extraction is also checked:
`BoundedPrime.selectPrimeAbove_prime`, `lt_selectPrimeAbove`, and
`selectPrimeAbove_lt_two_mul` give the semantic prime contract, including the
zero/one conventions. `MachinePrimitives.bertrandCandidatesComputableInPolyTime`,
`unaryDvdComputableInPolyTime`, `trialDivisionPairsComputableInPolyTime`,
`unaryCandidatePrimeComputableInPolyTime`, `primeSelectorComputableInPolyTime`,
and `selectedPrimeComputableInPolyTime` provide actual finite-machine witnesses.
The final selection bound is `1000(q+1)^6` for **unary** input/output naturals.
These number-theory components do not complete the SAT verifier or Cook--Levin.

## Initial audit

The initial declarations build with the pinned Lean and mathlib revisions.
`LeanNPHardness.Audit` reports:

- `ManyOneReduction.comp` depends on no axioms;
- `PolytimeManyOneReduction.refl` depends on `propext`,
  `Classical.choice`, and `Quot.sound`; and
- `PolytimeManyOneReduction.compOfWitness` depends on `propext` and
  `Quot.sound`; and
- `PolytimeManyOneReduction.reflComp` and
  `PolytimeManyOneReduction.compRefl` depend on `propext`,
  `Classical.choice`, and `Quot.sound`; and
- `MachineComposition.liftLeft_step` depends on `propext` and
  `Quot.sound`; and
- `MachineComposition.liftRight_step` depends on `propext` and
  `Quot.sound`; and
- `MachineComposition.middleAlphabetEquiv_symm_apply_apply` depends on
  `propext` and `Quot.sound`; and
- `MachineComposition.liftLeftControl_step` depends on `propext` and
  `Quot.sound`.
- `MachineComposition.liftLeftThenTransfer_step` and
  `MachineComposition.liftLeftThenTransfer_step_of_halt` depend on `propext`
  and `Quot.sound`.
- `MachineComposition.liftRightControl_step` depends on `propext` and
  `Quot.sound`.
- `MachineComposition.liftRightThenHalt_stepAux` depends on `propext` and
  `Quot.sound`.
- `MachineComposition.transferLabel_ne_fillInputLabel`,
  `transferLeftStacks_update`, and `transferRightStacks_update` depend on
  `propext` and `Quot.sound`.
- `MachineComposition.liftScratch_step` depends on `propext` and
  `Quot.sound`.
- `MachineComposition.reverseOutput_iteration_nonempty` and
  `reverseOutput_iteration_empty` depend on `propext`, `Classical.choice`, and
  `Quot.sound`.
- `MachineComposition.reverseOutput_whole_list` depends on `propext`,
  `Classical.choice`, and `Quot.sound`.
- `MachineComposition.fillInput_iteration_nonempty` depends on `propext`,
  `Classical.choice`, and `Quot.sound`; and
  `fillInput_iteration_empty` depends on `propext` and `Quot.sound`.
- `MachineComposition.fillInput_whole_list` depends on `propext`,
  `Classical.choice`, and `Quot.sound`.
- `MachineComposition.transfer_whole_list` depends on `propext`,
  `Classical.choice`, and `Quot.sound`.
- `MachineComposition.compositionProgram_left_step` and
  `compositionProgram_right_step` depend on `propext` and `Quot.sound`.
- `MachineComposition.compositionProgram_transfer_step` depends on `propext`
  and `Quot.sound`; and `compositionProgram_reverseOutput_whole_list`,
  `compositionProgram_fillInput_whole_list`, and
  `compositionProgram_transfer_whole_list` depend on `propext`,
  `Classical.choice`, and `Quot.sound`.
- `MachineComposition.compositionProgram_left_run` and
  `compositionProgram_left_run_to_transfer`, and
  `compositionProgram_left_evalsTo_transfer` depend on `propext` and
  `Quot.sound`.
- `MachineComposition.rightPhaseStacks_update`,
  `compositionProgram_right_step_preserving_left`,
  `compositionProgram_right_run`, `compositionProgram_right_evalsTo`,
  `rightEntryCfg_eq_rightPhaseCfg`, and
  `compositionProgram_rightEntry_evalsTo` depend on `propext` and
  `Quot.sound`.
- `MachineComposition.liftScratch_leftTransferEntryCfg_eq_transferStart`
  depends on `propext` and `Quot.sound`; and
  `compositionProgram_complete_run` and
  `compositionProgram_complete_evalsTo` depend on `propext`,
  `Classical.choice`, and `Quot.sound`.
- `MachineComposition.rightPhaseCfg_haltList` and
  `compositionMachine_outputs` depend on `propext`, `Classical.choice`, and
  `Quot.sound`.
- `MachineComposition.map_outputAlphabet_invFun_middleAlphabetEquiv` depends
  on `propext` and `Quot.sound`; `compositionComputable` additionally depends
  on `Classical.choice`.
- `MachineRuntime.stepAux_stack_length_le`, `run_stack_length_le`,
  `outputsInTime_output_length_le`, and
  `computableInPolyTime_output_length_le` depend on `propext`,
  `Classical.choice`, and `Quot.sound`.
- `MachineRuntime.polynomial_eval_mono`,
  `MachineComposition.outputSizePolynomial_eval`,
  `compositionTimePolynomial_eval`, `compositionMachine_outputsInTime`, and
  `compositionComputableInPolyTime` depend on `propext`,
  `Classical.choice`, and `Quot.sound`.
- `PolytimeManyOneReduction.comp` depends on `propext`, `Classical.choice`,
  and `Quot.sound`.
- `MachineAdapters.pairSplit_whole_list` and `pairSplit_evalsTo` depend on
  `propext` and `Quot.sound`; the canonical-encoding specialization
  `pairSplit_finEncoding_whole_list` additionally depends on
  `Classical.choice`.
- `MachineAdapters.pairRestore_whole_list`, `pairRestore_evalsTo`, and
  `pairRestore_finEncoding_whole_list` depend on `propext` and `Quot.sound`.
- `PairEncoding.leftSymbols_length_add_rightSymbols_length`,
  `MachineAdapters.pairAdapter_whole_list`, and `pairAdapter_evalsTo` depend
  on `propext` and `Quot.sound`; `pairAdapter_finEncoding_whole_list`
  additionally depends on `Classical.choice`.
- `MachineAdapters.pairReductionStacks_machine_update`,
  `pairReductionStacks_adapter_update`, `liftReduction_step`, and
  `pairInputTransfer_reverse_whole_list` depend on `propext` and
  `Quot.sound`; `pairInputTransfer_fill_whole_list` and
  `pairInputTransfer_whole_list` additionally depend on `Classical.choice`.
- `MachineAdapters.liftPairAdapter_stepAux`, `liftPairAdapter_step`,
  `liftPairAdapter_run`, and `liftPairAdapter_whole_list` depend on `propext`
  and `Quot.sound`.
- `MachineAdapters.liftPairAdapterThenTransfer_stepAux`,
  `liftPairInputTransferThenReduction_stepAux`,
  `liftReductionMachineControl_stepAux`, `pairReductionProgram_adapter_run`,
  `pairReductionProgram_transfer_run`,
  `pairReductionProgram_machine_step_preserving_adapter`,
  `pairReductionProgram_machine_run`, and
  `pairReductionProgram_machine_evalsTo` depend on `propext` and
  `Quot.sound`; `pairReductionProgram_preprocess_transfer_whole_list`
  additionally depends on `Classical.choice`.
- `MachineAdapters.pairOutputTransfer_whole_list` depends on `propext`,
  `Classical.choice`, and `Quot.sound`.
- `MachineAdapters.liftPairReductionThenOutput_stepAux`,
  `pairReductionOutputProgram_reduction_run`,
  `pairReductionOutputProgram_halt_to_output`,
  `liftPairOutputTransferControl_stepAux`, and
  `pairReductionOutputProgram_output_run` depend on `propext` and
  `Quot.sound`.
- `MachineAdapters.pairReductionOutputProgram_complete_run` and
  `pairReductionOutputProgram_complete_evalsTo` depend on `propext`,
  `Classical.choice`, and `Quot.sound`.
- `MachineAdapters.pairReductionMachine`, `pairReductionAux`,
  `pairReductionMachine_initList`, `pairReductionMachine_done_step`,
  `pairReductionMachine_outputs`, and `pairReductionMachine_outputs_steps`
  depend on `propext`, `Classical.choice`, and `Quot.sound`.
- `MachineAdapters.pairReductionComputable`,
  `pairReductionComputable_outputs_steps`, `pairReductionTimePolynomial`,
  `pairReductionTimePolynomial_eval`, and `pairReductionComputableInPolyTime`
  depend on `propext`, `Classical.choice`, and `Quot.sound`.
- `EncodedLanguage.PolytimeReducesTo`, `EncodedLanguage.InP`,
  `EncodedLanguage.PolytimeDecider.ofAcceptsIff`, and
  `EncodedLanguage.PolytimeDecider.toInP` depend on `propext` and
  `Quot.sound`.
- `EncodedLanguage.PolytimeDecider.pullback` and
  `EncodedLanguage.InP.of_reduction` depend on `propext`,
  `Classical.choice`, and `Quot.sound`.
- `EncodedLanguage.PolytimeVerifier.pullbackCertificateBound`,
  `pullbackCertificateBound_eval`, and `pullback_complete` depend on `propext`,
  `Classical.choice`, and `Quot.sound`.
- `EncodedLanguage.PolytimeVerifier.pullback`, `pullback_verify`,
  `pullback_certificateEncoding`, and `EncodedLanguage.InNP.of_reduction`
  depend on `propext`, `Classical.choice`, and `Quot.sound`.
- `PairEncoding.finEncoding`, `finEncoding_encode_length`,
  `EncodedLanguage.PolytimeVerifier.accepts_iff_exists_certificate`, and
  `EncodedLanguage.InNP`, and `EncodedLanguage.PolytimeVerifier.toInNP` depend
  on `propext`, `Classical.choice`, and `Quot.sound`.
- `UnitEncoding.finEncoding` depends on `propext` and `Quot.sound`;
  `MachineAdapters.ignoreUnitCertificate`,
  `EncodedLanguage.PolytimeDecider.toUnitVerifier`, and
  `EncodedLanguage.inP_toInNP` additionally depend on `Classical.choice`.
- `EncodedLanguage.NPHard`, `EncodedLanguage.NPComplete`,
  `EncodedLanguage.NPHard.of_reduction`, and the `EncodedLanguage.NPComplete`
  projection and construction theorems depend on `propext`,
  `Classical.choice`, and `Quot.sound`.
- `MachineComposition.compositionAux` depends on `propext`,
  `Classical.choice`, and `Quot.sound`.
- `CNF.Literal.eval_eq_true` depends on `propext`; `Clause.eval_eq_true`,
  `Formula.eval_eq_true`, `Formula.satisfiable_iff_exists_eval`,
  `Formula.satisfiable_nil`, `Formula.not_satisfiable_of_nil_mem`, and
  `Formula.exactWidth_repeated_triple` depend on `propext` and `Quot.sound`.
  The semantic language definitions `CNF.SAT` and `CNF.ExactKSAT` depend on
  no axioms. These results do not supply a finite certificate encoding or a
  polynomial-time machine for evaluating formulas.
- The fourteen `CNFEncoding` audits cover literal packing, nested-list
  round-trip and clause lengths, the formula decoder, finite encoding,
  injectivity and exact encoded length, and the encoded language interfaces.
  `Formula.toNatLists_clause_lengths` and `Formula.encode_length` use only
  `propext` and `Quot.sound`; the other twelve use only `propext`,
  `Classical.choice`, and `Quot.sound`. These encoding results do not supply
  a verifier machine or its runtime bound.
- The fourteen new finite-certificate and supporting binary-size audits pass.
  `BinaryNatLists.encodeNat_length_eq_size`, `natWireSize_mono`,
  `Formula.vars_payloadSize_le_encodedSize`, `vars_length_le_encodedSize`,
  `trueVariables_encode_length_le`, and
  `satisfiable_iff_exists_bounded_certificate` use only `propext`,
  `Classical.choice`, and `Quot.sound`. `Literal.eval_congr` and
  `Formula.assignment_trueVariables` use only `propext`; the other six use
  only `propext` and `Quot.sound`. The full build passed 2,197 jobs on
  2026-09-11. These results establish certificate semantics and bit bounds;
  they do not supply the polynomial-time TM2 verifier.

- The fifteen `CNFNormalization` audits pass. Clause/formula
  `eval_normalizeThree` use only `propext`; `Formula.encodedSize_eq` and
  `satisfiable_normalizeThree` use only `propext` and `Quot.sound`; the other
  eleven use only `propext`, `Classical.choice`, and `Quot.sound`.
  Full `lake build` passed 2,198 jobs on 2026-09-12. These results establish
  short-clause normalization semantics and a linear encoded-output bound,
  with no TM2 runtime or arbitrary-width SAT reduction claimed.

- The seven `BinaryEqualityMachine` audits pass. `encodeNat_eq_iff` uses
  only `propext` and `Quot.sound`; the other six use only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passed 2,199 jobs
  on 2026-09-13. The 44-file source/config scan found only the existing
  explanatory `proof_wanted` comment. Equality starts with two independently
  supplied Boolean stacks; no serialized-input adapter or SAT verifier is
  asserted by these kernel results.

- The seven `PreservingBinaryEqualityMachine` audits pass with only
  `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build` passed
  2,200 jobs on 2026-09-14; all 229 reported axiom lists contain only these
  standard axioms. The 45-file source/config scan found only the existing
  explanatory `proof_wanted` comment. These results include the scan,
  restoration, complete word/natural execution, and linear bit bounds;
  serialized certificate traversal and a polynomial-time verifier remain
  separate obligations.

- The eight `FrameExtractionMachine` audits pass with only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passed 2,201 jobs
  on 2026-09-15; all 237 reported axiom lists contain only these standard
  axioms, with three additional axiom-free reports. The 46-file source/config
  scan found only the existing explanatory `proof_wanted` comment. These
  results establish exact ordered extraction and a linear bound for a
  complete frame, including the empty payload. Outer list counting,
  certificate traversal, and the full verifier remain separate obligations.

- The nine `FrameComparisonMachine` audits pass with only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passed 2,202 jobs
  on 2026-09-16; all 246 reported axiom lists contain only these standard
  axioms, with three additional axiom-free reports. The 47-file source/config
  scan found only the existing explanatory `proof_wanted` comment. Both
  component simulations and exact/linear complete-frame comparison costs
  are checked. The query is preloaded; outer list counting, certificate
  traversal, and the full verifier remain separate obligations.

- The eleven `CertificateCountMachine` audits pass with only `propext`,
  `Classical.choice`, and `Quot.sound`; the canonical zero characterization
  uses only `propext` and `Quot.sound`. Full `lake build` passed 2,203 jobs
  on 2026-09-17. All 257 reported axiom lists use only these standard axioms,
  with three additional axiom-free reports. The 48-file source/config scan
  found only the existing explanatory `proof_wanted` comment. The checked
  header loader retains the binary count and unread list body and selects
  the zero/nonzero continuation with exact and linear bounds. It assumes
  canonical complete headers; decrement, traversal, and the full verifier
  remain separate obligations.

- The eight `CertificateComparisonMachine` audits pass with only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passed 2,204 jobs
  on 2026-09-18; all 265 reported axiom lists use only these standard axioms,
  with three additional axiom-free reports. The 49-file source/config scan
  found only the existing explanatory `proof_wanted` comment. Exact finite
  runs preserve arbitrary remaining-count contents, with the same comparison
  runtime and a checked nonempty certificate-body interface. Execution ends
  at a continuation before its halt; decrement, membership accumulation,
  the traversal dispatcher, and the full SAT verifier remain pending.

- The seven `CertificatePredecessorMachine` audits pass with only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passed 2,205 jobs
  on 2026-09-19; all 272 reported axiom lists use only these standard axioms,
  with three additional axiom-free reports. The 50-file source/config scan
  found only the existing explanatory `proof_wanted` comment. The predecessor
  preserves four unrelated stacks with unchanged component step count and
  bound `2b + 3`; the canonical-natural and certificate-tail interfaces are
  checked. The result is on `candidate`, so ordered transfer to `remaining`
  and a complete in-place decrement remain separate obligations.

- The eight ordered-transfer and predecessor-length audits pass with only
  `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build` passed
  2,206 jobs on 2026-09-20; all 280 reported axiom lists use only these
  standard axioms, with three further axiom-free reports. The 51-file
  source/config scan found only the existing explanatory `proof_wanted`
  comment. `CertificateCountTransfer.whole_word` proves exact ordered
  transfer in `2p + 2` steps; the predecessor-result interfaces bound this
  by `2b + 2` in the original count's bit length. Predecessor execution
  and transfer still require a shared dispatcher before in-place decrement
  or complete certificate traversal can be claimed.

- The ten `CertificateDecrementMachine` audits pass with only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passed 2,207 jobs
  on 2026-09-21; all 290 reported axiom lists use only these standard
  axioms, with three further axiom-free reports. The 52-file source/config
  scan found only the existing explanatory `proof_wanted` comment.
  `whole_word` connects predecessor and ordered transfer with exact summed
  cost, and `evalsToInTime` bounds in-place decrement by `4b + 5` for
  original count bit length `b`. The natural and certificate-tail interfaces
  retain query, unread frames, and prior output. Comparison/decrement
  integration, membership accumulation, header dispatch, full traversal,
  and the SAT verifier remain separate obligations.

- The ten `CertificateStepMachine` audits pass with only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passed 2,208 jobs
  on 2026-09-22; all 300 reported axiom lists use only these standard
  axioms, with three further axiom-free reports. The 53-file source/config
  scan found only the existing explanatory `proof_wanted` comment.
  `whole_frame` connects framed comparison and in-place decrement with
  exact summed cost; `evalsToInTime` bounds it by `2q + 2f + 4b + 8`.
  `list_head_evalsToInTime` consumes one certificate entry, retains the
  equality result and query, and restores the tail count while preserving
  all later frames. The final continuation halt is excluded. Membership
  accumulation, header dispatch, malformed-input handling, full traversal,
  and the SAT verifier remain separate obligations.

- The eleven `CertificateMembershipStepMachine` audits pass. The semantic
  `accumulated_eq_true_iff` uses only `propext`; the ten machine/execution
  declarations use only `propext`, `Classical.choice`, and `Quot.sound`.
  Full `lake build` passed 2,209 jobs on 2026-09-23; all 311 reported axiom
  lists contain only those standard axioms, with three further axiom-free
  reports. The 54-file source/config scan found only the existing explanatory
  `proof_wanted` comment. `accumulate_step` combines the two leading output
  bits in one step, and `whole_frame` connects it to comparison/decrement
  with exact cost plus one. `evalsToInTime` bounds the total by
  `2q + 2f + 4b + 9`; the natural and certificate-head interfaces preserve
  prior matches, query, unread frames, and the exact tail count. Execution
  ends at a live continuation before its halt. Header dispatch, repeated
  membership steps, malformed-input rejection, and the verifier remain pending.

- The fifteen `CertificateMembershipLoopMachine` audits pass. The Boolean
  lemmas `membership_cons` and `result_eq_true_iff` use only `propext` and
  `Quot.sound`; the other thirteen declarations use only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passed 2,210 jobs
  on 2026-09-24; all 326 reported axiom lists contain only these standard
  axioms, with three further axiom-free reports. The 55-file Lean source/config
  scan found only the existing explanatory `proof_wanted` comment. `whole_list`
  checks complete repeated execution with exact count, membership semantics,
  query/suffix preservation, and empty final work stacks. `runSteps_le_bit_bound`
  gives the polynomial `F * (2q + 4F + 11) + 2F + 1` in query/body bits.
  Canonical count, query, and accumulator are preloaded; header dispatch,
  accumulator initialization, malformed-input rejection, and the full verifier
  remain separate obligations. The final continuation halt is excluded.

- The ten `CertificateMembershipMachine` audits pass. `result_eq_true_iff`
  uses only `propext` and `Quot.sound`; the other nine declarations use only
  `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build` passed
  2,211 jobs on 2026-09-25; all 336 reported axiom lists contain only these
  standard axioms, with three further axiom-free reports. The 56-file Lean
  source/config scan found only the existing explanatory `proof_wanted`
  comment. `header_whole_frame` includes false initialization and loop entry
  in the exact `3b + 3` extraction cost. `whole_list` proves membership from
  the complete encoded certificate, and `runSteps_le_bit_bound` gives
  `N * (2q + 4N + 16) + 4` in query/full-certificate bit lengths. The query
  remains preloaded; canonical complete encodings are assumed, and the final
  continuation halt is excluded. Serialized query loading, malformed-input
  rejection, literal/formula evaluation, and the full verifier remain pending.

- The ten `SerializedMembershipMachine` audits pass. `result_eq_true_iff`
  uses only `propext` and `Quot.sound`; the other nine declarations use only
  `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build` passed
  2,212 jobs on 2026-09-27; all 346 reported axiom lists contain only those
  standard axioms, with three further axiom-free reports. The 57-file Lean
  source/config scan found only the existing explanatory `proof_wanted`
  comment. `query_whole_frame` loads a leading framed query in exact cost
  `3q + 3`; `whole_input` joins it to complete certificate traversal while
  preserving query and input/output suffixes and emptying count/work stacks.
  `runSteps_le_bit_bound` proves `M * (4M + 19) + 7` in full serialized
  input bits. Canonical complete encodings are assumed, and the final
  continuation halt is excluded. Query cleanup, function-level encoding and
  polynomial-time witness packaging, malformed-input rejection, and the full
  SAT verifier remain separate obligations.

- The ten `CanonicalMembershipMachine` audits pass with only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passed 2,213 jobs
  on 2026-09-28; all 356 reported axiom lists contain only those standard
  axioms, with three further axiom-free reports. The 58-file Lean source/config
  scan found only the existing explanatory `proof_wanted` comment.
  `cleanup_run` preserves all six other stacks and halts after exactly
  `q + 1` steps. `whole_input` joins serialized membership, one cleanup-entry
  step, and that drain. `outputsInTime` reaches canonical `haltList` output,
  with all non-output stacks empty and initial control restored, within
  `M * (4M + 20) + 9` steps in full serialized input bits, including the final
  halt. Function-level encoding/witness packaging, malformed-input rejection,
  literal/formula evaluation, exact-width checking, the full SAT verifier,
  exact 3-SAT NP membership, and Cook--Levin remain pending.

- The ten `MembershipComputable` audits pass. The six encoding declarations
  and two Boolean semantic lemmas use only `propext` and `Quot.sound`;
  `timePolynomial_eval` and `computableInPolyTime` additionally use
  `Classical.choice`. Full `lake build` passed 2,214 jobs on 2026-09-29;
  all 366 reported axiom lists contain only these standard axioms, with
  three further axiom-free reports. The 59-file Lean source/config scan
  found only the existing explanatory `proof_wanted` comment. The framed
  `Nat × List Nat` encoding has a checked round trip and exact additive
  bit length; the polynomial-time witness uses the already checked seven-stack
  membership machine, including cleanup and the final halt. Its bound is
  `M * (4M + 20) + 9` in full encoded input bits. Malformed-stream machine
  rejection, certificate preservation/copying, literal/formula evaluation,
  exact-width checking, the full SAT verifier, exact 3-SAT NP membership,
  and Cook--Levin remain pending.

- The seven `BooleanCopyMachine` audits pass with only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passed 2,215 jobs
  on 2026-09-30; all 373 reported axiom lists contain only these standard
  axioms, with three further axiom-free reports. The 60-file Lean
  source/config scan found only the existing explanatory `proof_wanted`
  comment. `whole_word` restores the source and provides an ordered working
  copy above an arbitrary target suffix in exactly `2n + 2` steps, including
  both exhaustion transitions. Scratch empties and control resets at a live
  continuation before its halt. The certificate interface retains the entire
  framed encoding, including count and repetitions. Dedicated-stack loading,
  repeated-membership integration, literal/formula evaluation, exact-width
  checking, the full SAT verifier, exact 3-SAT NP membership, and Cook--Levin
  remain pending.

- The ten `PreservingMembershipMachine` audits pass with only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passed 2,216 jobs
  on 2026-10-01; all 383 reported axiom lists contain only these standard
  axioms, with three further axiom-free reports. The 61-file Lean source/config
  scan found only the existing explanatory `proof_wanted` comment.
  `whole_list` retains the complete certificate and query while emitting
  membership from a working copy, with arbitrary input/output suffixes and
  empty count/work stacks. The exact cost includes copying and its entry
  transition; `runSteps_le_bit_bound` gives `N * (2q + 4N + 18) + 7`.
  The final live continuation halt is excluded. Dedicated-stack loading,
  repeated-query dispatch, literal/formula evaluation, exact-width checking,
  the full SAT verifier, exact 3-SAT NP membership, and Cook--Levin remain pending.

The source tree contains no `sorry`, `admit`, project-defined `axiom`, or
`unsafe` declaration.


- The twelve `ReusableMembershipMachine` audits pass. `result_eq_true_iff`
  uses only `propext` and `Quot.sound`; the eleven machine/execution results
  use only `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build`
  passed 2,217 jobs on 2026-10-02; all 395 reported axiom lists use only these
  standard axioms, with three further axiom-free reports. The 62-file Lean
  source/config scan found only the existing explanatory `proof_wanted`
  comment. The checked framed lookup retains backup and suffixes and clears
  query/work stacks with exact cost and a polynomial bit bound. Backup loading,
  repeated-query dispatch, and the full SAT verifier remain separate obligations.

- The eight `QueryMembershipMachine` audits pass with only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passed 2,218 jobs
  on 2026-10-03; all 403 reported axiom lists use only these standard axioms,
  with three further axiom-free reports. The 63-file Lean source/config scan
  found only the existing explanatory `proof_wanted` comment. Arbitrary
  contents on the ninth stack survive every lifted statement and exact run,
  with the original runtime bound. `list_head` retains the unread query frames
  and original outer count; decrementing that count and dispatching repeated
  queries are still pending. This is a preserved-data kernel with a preloaded
  certificate, not a completed SAT verifier or canonical full-verifier output.

- The thirteen `QueryMembershipStepMachine` audits pass with only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passed 2,219 jobs
  on 2026-10-04; all 416 reported axiom lists use only these standard axioms,
  with three further axiom-free reports. The 64-file Lean source/config scan
  found only the existing explanatory `proof_wanted` comment. The combined
  lookup/decrement restores the exact query-tail count, retains backup and
  suffixes, and clears the workspace with exact execution and a polynomial
  bit bound. Its one-step phase transition is counted; final continuation
  halt, header loading, repeated dispatch, and the full verifier remain outside
  this contract.

- The twelve `QueryMembershipLoopMachine` audits pass. `results_cons` and
  `results_length` use only `propext` and `Quot.sound`; the ten machine/runtime
  declarations additionally use `Classical.choice`. Full `lake build` passed
  2,220 jobs on 2026-10-05; all 428 reported axiom lists use only those standard
  axioms, with three further axiom-free reports. The 65-file Lean source/config
  scan found only the existing explanatory `proof_wanted` comment. Complete
  canonical query-body traversal now has exact execution and a polynomial
  bound in query-body/full-certificate bits, with preserved backup and suffixes,
  empty count/workspace stacks, and one output bit per query occurrence in
  reverse query order. Count/certificate loading and the full verifier remain
  separate obligations; the final live continuation halt is excluded.

- The nine `EncodedQueryMembershipMachine` audits pass with only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passed 2,221 jobs
  on 2026-10-06; all 437 reported axiom lists use only these standard axioms,
  with three further axiom-free reports. The 66-file Lean source/config scan
  found only the existing explanatory `proof_wanted` comment. Complete query
  encodings now include header loading and loop entry, with exact summed cost
  and the polynomial bound in full query-list/certificate bits. The retained
  certificate, suffixes, repeated output occurrences, and empty final workspace
  are checked. Only the certificate remains preloaded; its loading, full verifier
  integration, and canonical halting output remain separate obligations.


- The ten `SerializedQueryMembershipMachine` audits pass. `encodeInput_length`
  uses only `propext` and `Quot.sound`; the nine machine/runtime declarations
  additionally use `Classical.choice`. Full `lake build` passed 2,222 jobs on
  2026-10-07; all 447 reported axiom lists use only those standard axioms, with
  three further axiom-free reports. The 67-file Lean source/config scan found
  only the existing explanatory `proof_wanted` comment. The leading outer
  certificate frame is loaded into backup before complete query-list processing,
  with exact summed execution and the cubic bound in total serialized input
  bits. No certificate or count is preloaded; backup, suffixes, and repeated
  output occurrences are retained. Backup cleanup, canonical halting output,
  and the full SAT verifier remain separate obligations. The final live
  continuation halt is excluded.

- The ten `CanonicalQueryMembershipMachine` audits pass with only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passed 2,223 jobs
  on 2026-10-08; all 457 reported axiom lists contain only these standard
  axioms, with three further axiom-free reports. The 68-file Lean source/config
  scan found only the existing explanatory `proof_wanted` comment. The checked
  backup drain preserves all other stacks in exactly `N + 1` steps. Complete
  serialized execution includes cleanup entry and reaches canonical `haltList`
  output with initial control and all non-output stacks empty, bounded by
  `S * (S * (2S + 18) + 8S + 27) + 9` in total serialized input bits. Repeated
  occurrences and reverse query order are retained. Function-level packaging,
  malformed-input rejection, and the full SAT verifier remain separate.

- The twelve `QueryMembershipComputable` audits pass. Seven encoding results
  and three list-semantic results use only `propext` and `Quot.sound`;
  `timePolynomial_eval` and `computableInPolyTime` additionally use
  `Classical.choice`. Full `lake build` passed 2,224 jobs on 2026-10-09;
  all 469 reported axiom lists contain only these standard axioms, with three
  further axiom-free reports. The 69-file Lean source/config scan found only
  the existing explanatory `proof_wanted` comment. The serialized pair has
  checked prefix parsing, round trip, injectivity, decoder suffix rejection,
  and exact bit length. The polynomial-time witness uses the existing canonical
  nine-stack machine and raw Boolean-list output, retaining one bit per query
  occurrence in reverse order, including cleanup and final halt in its cubic
  bit bound. Conversion from the verifier's tagged pair encoding,
  literal/formula evaluation, exact-width checking, malformed-stream machine
  rejection, exact 3-SAT NP membership, and Cook--Levin remain pending.


- The eleven `LiteralEvaluationMachine` audits pass. The two independent
  semantic results use only `propext` and `Quot.sound`; the nine machine/runtime
  declarations additionally use `Classical.choice`. Full `lake build` passed
  2,225 jobs on 2026-10-10; all 480 reported axiom lists contain only these
  standard axioms, with three further axiom-free reports. The 70-file Lean
  source/config scan found only the existing explanatory `proof_wanted` comment.
  The eight-stack wrapper retains supplied polarity through the exact lookup
  run and applies conditional negation in one additional step. `whole_literal`
  agrees with `CNF.Literal.eval` under the certificate assignment, preserving
  backup and suffixes and clearing workspace. Its bound is
  `N * (2q + 4N + 18) + 4q + 13` in raw variable/full-certificate bits.
  Polarity and backup remain preloaded; serialized literal extraction, clause
  aggregation, exact-width checking, canonical full-verifier output, exact
  3-SAT NP membership, and Cook--Levin remain pending. The live continuation's
  final halt is excluded.


- The nine `PackedLiteralMachine` audits pass. The two encoding identities
  use only `propext` and `Quot.sound`; the seven machine/execution results
  additionally use `Classical.choice`. Full `lake build` passed 2,226 jobs
  on 2026-10-11; all 489 reported axiom lists contain only these standard
  axioms, with three further axiom-free reports. The 71-file Lean source/config
  scan found only the existing explanatory `proof_wanted` comment.
  `whole_literal` loads the formula encoding's packed literal into its polarity
  and raw variable in exactly `3b + 4` steps, covering both signs and positive
  zero's empty payload. The full-frame bound is `2L + 2`; unread input and
  arbitrary query contents survive and both work stacks empty. This five-stack
  loader remains separate from the eight-stack evaluation machine; combined
  packed-literal evaluation, clause aggregation, exact-width checking, and the
  full verifier remain pending. The final live continuation halt is excluded.


- The thirteen new packed-evaluation audits pass: both `whole_raw_query`
  entry theorems and the eleven `PackedLiteralEvaluationMachine` declarations
  use only `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build`
  passed 2,227 jobs on 2026-10-12; all 502 reported axiom lists contain only
  those standard axioms, with three further axiom-free reports. The 72-file
  Lean source/config scan found only the existing explanatory `proof_wanted`
  comment. The combined eight-stack machine consumes a canonical packed
  literal frame, carries the extracted polarity into raw lookup, drains the
  query, and emits the exact literal value while retaining the full certificate
  and arbitrary input/output suffixes. Exact cost is
  `3b + q + PreservingMembership.runSteps + 8`; the complete-frame bound is
  `N * (2L + 4N + 18) + 2L + 13`. Both signs, positive zero's empty payload,
  empty certificates, and repeated entries are covered. Backup remains
  preloaded; the final live continuation halt, clause aggregation, exact-width
  checking, the full verifier, exact 3-SAT NP membership, and Cook--Levin remain
  separate obligations.


- The twelve `ClauseEvaluationStepMachine` audits pass. The two independent
  semantic lemmas use only `propext`; the ten machine/runtime declarations
  use only `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build`
  passed 2,228 jobs on 2026-10-13; all 514 reported axiom lists contain only
  those standard axioms, with three further axiom-free reports. The 73-file
  Lean source/config scan found only the existing explanatory `proof_wanted`
  comment. `whole_literal` adds exactly one accumulation step to checked
  packed evaluation; `whole_literal_append` connects its result to the value
  of the processed clause with this literal appended. The full-frame bound
  is `N * (2L + 4N + 18) + 2L + 14`. Both signs, zero, empty certificates,
  arbitrary prior accumulators, and repetitions are covered; certificate,
  unread input, and output suffix survive and workspace empties. Backup and
  accumulator remain preloaded. An independent outer literal count, repeated
  clause/formula traversal, exact-width checking, canonical full-verifier
  output, exact 3-SAT NP membership, and Cook--Levin remain pending; the final
  live continuation halt is excluded.


- The nine `ClauseLiteralMachine` audits pass with only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passed 2,229 jobs
  on 2026-10-14; all 523 reported axiom lists contain only those standard
  axioms, with three further axiom-free reports. The 74-file Lean source/config
  scan found only the existing explanatory `proof_wanted` comment.
  Every component statement and exact run preserves an arbitrary ninth-stack
  word without extra steps. `clause_head` retains all unread literal frames
  and the original outer count; `clause_head_append` connects the accumulated
  result to the value of the processed prefix with this literal appended.
  Both signs, zero, empty certificates, and repeated occurrences are covered.
  The bound remains `N * (2L + 4N + 18) + 2L + 14`, independent of the outer
  word. Certificate, accumulator, and count are preloaded; outer decrement,
  repeated clause/formula traversal, exact-width checking, canonical full-verifier
  output, exact 3-SAT NP membership, and Cook--Levin remain pending. The final
  live continuation halt is excluded.

- The ten `UnarySplitMachine` audits pass on 2026-10-15. Four literal/mark
  encoding lemmas use only `propext`; `flatMap_dbl_clause` and
  `signCount_clause` additionally use `Quot.sound`; the four machine-run
  results (`extractHandlers_exits`, `extract_exits`, `extract_clause_exits`,
  `moveLit_exits`) also use `Classical.choice`. Full `lake build` passed
  2,265 jobs, including the newly registered module. All 589 reported axiom
  lists use only these three standard axioms, with three further axiom-free
  reports. The 110-file Lean source/config scan found only the existing
  explanatory `proof_wanted` comment. No warnings in the repaired module;
  existing dependency-module linter warnings remain. These are bounded
  runs of clause-processing routines, with explicit initial stack and flag
  conditions; full exact-3-SAT compilation and its polynomial bound remain
  pending. The existing unary Cook--Levin hardness audits also pass.


- On 2026-10-16 the twelve `CNFRenaming` audits pass. Generic
  `rename_clause_lengths`, `eval_rename`, and `exactWidth_denseRename` use
  `propext` and `Quot.sound`; the other nine also use `Classical.choice`.
  Full `lake build` passes 2,469 jobs on Lean/mathlib v4.35.0. All 642 axiom
  lists use only those three standard axioms; three further declarations are
  axiom-free. The 129-file Lean source/config scan finds only the existing
  explanatory `proof_wanted` comment. The new module has no warnings.
  Assignment transport, exact dense support, SAT/exact-k-SAT equivalence,
  preserved occurrence shape, and the `n * (n + 1)` unary-output bound in
  original binary bits are checked. A polynomial-time TM2 renaming machine
  remains a separate obligation.

- On 2026-10-17 the twelve `FirstMatchMachine` audits pass, each using only
  `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build` passes
  2,470 jobs; all 654 reported axiom lists contain only those standard axioms,
  with three further axiom-free reports. The 130-file project Lean/config
  scan finds only the existing explanatory `proof_wanted` comment. The new
  module has no warnings. Exact `m + 1` scan and `3m + 2` postprocessing runs,
  canonical output, composed polynomial-time first-member lookup, singleton
  `idxOf`/absence semantics, and the `denseIndex` bridge are checked. The
  complete dense-renaming machine remains pending.


- On 2026-10-18 the twelve `DictionaryLookup` audits pass: eleven use only
  `propext`, `Classical.choice`, and `Quot.sound`; `lookup_denseIndex` is
  axiom-free. Full `lake build` passes 2,471 jobs, with 665 standard axiom
  lists and four axiom-free reports. The 131-file project Lean/config scan
  finds only the existing explanatory `proof_wanted` comment. The new module
  has no warnings. Direct `List.idxOf` lookup is polynomial in the complete
  `FramedNatLookup` input bit length and retains the prior machine and time
  polynomial verbatim. Encoding round trip, singleton and suffix rejection,
  exact bit length, semantic lookup interfaces, and the unary-output size
  bound are checked. Full polynomial-time dense renaming remains pending.

- On 2026-10-19 the eight new duplication/retained-input audits pass, each
  using only `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build`
  passes 2,472 jobs; all 673 axiom lists contain only those standard axioms,
  with four further axiom-free reports. The 132-file Lean source/config scan
  finds only the existing explanatory `proof_wanted` comment. The new and
  modified machine modules have no warnings. Exact `6n + 3` duplication,
  canonical tagged output, generic polynomial-time input retention, and
  dictionary lookup retaining its original query/dictionary are checked.
  Input duplication is charged in the original encoded input length; no
  preloaded backup is assumed. Full polynomial-time dense renaming remains
  pending.

- On 2026-10-20 the ten `DictionaryLookupEncoding` audits pass, each using
  only `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build`
  passes 2,473 jobs; all 683 axiom lists use only those standard axioms,
  with four further axiom-free reports. The 133-file Lean source/config
  scan finds only the existing explanatory `proof_wanted` comment. The new
  module has no warnings. Exact `3q + 2d + 8` conversion, canonical halting
  output, linear `3X + 8` identity re-encoding, polynomial lookup on tagged
  input, and retention of the original tagged pair are checked. Component
  lengths count bits; the source-size measure counts tagged symbols.
  Dictionary construction and full polynomial-time dense renaming remain
  pending.

- On 2026-10-21 the twelve `FramedSucc` audits pass, each using only
  `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build` passes
  2,474 jobs; all 695 reported axiom lists contain only those standard
  axioms, with four further axiom-free reports. The 134-file Lean/config
  scan finds only the existing explanatory `proof_wanted` comment. The new
  module has no warnings. Exact framed successor, both suffix invariants,
  list-header specialization, two-bit output-growth bound, canonical halt,
  and polynomial `2X + 4` in full framed input bits are checked. Tagged-pair
  cons and full polynomial-time dense renaming remain pending.

- On 2026-10-22 the ten new routine-extension/list-cons audits pass.
  `extendedStacks_inr` is axiom-free; stack-update, statement, step and run
  simulation use only `propext` and `Quot.sound`. `extend_exits` and the four
  `FramedListCons` audits additionally use `Classical.choice`. The full
  `lake build` passes 2,476 jobs, with no new-module warnings; the 136-file
  project Lean/config scan finds only the existing explanatory
  `proof_wanted` comment. Reassembly and header update now produce the full
  encoding of `x :: xs` from two supplied stacks, with exact cost and the
  separate linear bound `6(q + d) + 18`. Tagged-input loading and a standalone
  polynomial-time cons witness remain unclaimed.

- On 2026-10-23 the seven `TaggedFramedListCons` audits pass, each using only
  `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build` passes
  2,477 jobs; all 711 nonempty axiom reports use only these standard axioms,
  and five further reports are axiom-free. The 137-file Lean/config scan finds
  only the existing explanatory `proof_wanted` comment. The new module has no
  warnings. Exact `3n + 3` loading, full cons serialization, canonical output,
  and the standalone `9X + 21` polynomial witness are checked in the original
  tagged input length. Deduplicated dictionary construction and full dense
  renaming remain pending.

- On 2026-10-24 the fifteen new dictionary-construction/size audits pass.
  `mem_insert`, `nodup_insert`, `suffix_extend`, and `extend_sublist` use only
  `propext` and `Quot.sound`; the other eleven additionally use
  `Classical.choice`. Full `lake build` passes 2,478 jobs; all 726 nonempty
  axiom reports use only these standard axioms, with five axiom-free reports.
  The 138-file Lean/config scan finds only the existing explanatory
  `proof_wanted` comment. The new and modified modules have no warnings.
  Conditional insertion, seeded suffix preservation, exact tail-first
  `List.dedup` order, nonincreasing framed output size, and the `3n + 1`
  CNF-dictionary bit bound are checked. The insertion/fold TM2 implementation
  and full polynomial-time dense renaming remain separate obligations.

- On 2026-10-25 the eight tagged-membership/branch-interface audits pass.
  The seven `TaggedMembership` declarations use only `propext`,
  `Classical.choice`, and `Quot.sound`; `DictionaryConstruction.insert_eq_membership`
  uses only `propext` and `Quot.sound`. Full `lake build` passes 2,479 jobs;
  all 734 nonempty axiom reports use only the three standard axioms, and five
  further reports are axiom-free. The 139-file Lean/config scan finds only
  the existing explanatory `proof_wanted` comment. No new/modified-module
  warnings occur. Exact `4n + 2` tag erasure, unchanged serialized size,
  polynomial Boolean membership from tagged input, and retention of the
  original pair are checked. The linear cost is for conversion alone;
  membership and retention use the checked generic composition polynomials.
  Conditional insertion and full dense-renaming runtime remain pending.


- On 2026-10-26 the nine `DictionaryInsert` audits pass, each using only
  `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build` passes
  2,480 jobs; all 743 nonempty axiom reports contain only these standard
  axioms, and five further reports are axiom-free. The 140-file Lean/config
  scan finds only the existing explanatory `proof_wanted` comment. The new
  module has no warnings. Exact dictionary projection, outer-tag loading,
  Boolean dispatch, both branches and canonical halting output are checked.
  `selectComputableInPolyTime` has the linear bound `13X + 24` in the complete
  nested tagged input; `computableInPolyTime` computes conditional insertion
  from one original tagged pair through the checked composition polynomial,
  including membership and copying. The seeded fold and full dense-renaming
  runtime remain pending.


- On 2026-10-27 the fourteen new frame-transfer/reversal/order audits pass.
  Eleven use only `propext`, `Classical.choice`, and `Quot.sound`;
  `FrameMove.runSteps_eq_frame_length` and
  `DictionaryConstruction.extend_eq_foldl_reverse` use only `propext` and
  `Quot.sound`; `FrameReverse.output_length` uses only `propext`.
  Full `lake build` passes 2,482 jobs; all 757 nonempty reports contain only
  the three standard axioms, and five further reports are axiom-free. The
  142-file Lean/config scan finds only the existing explanatory `proof_wanted`
  comment. There are no new/modified-module warnings. Exact single-frame
  transfer, complete isolated-body reversal, suffix/workspace invariants,
  unchanged output length and canonical halting output are checked. The
  `5B + 1` bound is in isolated frame-body bits; list-header separation, the
  seeded insertion loop and full dense-renaming runtime remain pending.

- On 2026-10-28 all ten `FramedListReverse` audits pass, using only `propext`,
  `Classical.choice`, and `Quot.sound`. Full `lake build` passes 2,483 jobs;
  all 767 nonempty reports contain only these standard axioms, with five
  further axiom-free reports. The 143-file Lean/config scan finds only the
  existing explanatory `proof_wanted` comment. The new module has no warnings.
  Header separation, body reversal with arbitrary retained header/seed,
  complete preparation, header reassembly, unchanged encoded size and
  canonical halting output are checked. Preparation is bounded by `6n + 5`
  in full source bits; `computableInPolyTime` gives full framed-list reversal
  with `10X + 7`. The seeded dictionary fold and full dense-renaming runtime
  remain pending.

- On 2026-10-29 all nine `DictionaryInsertInput` audits pass, using only
  `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build` passes
  2,484 jobs; all 776 nonempty reports use only these standard axioms, with
  five further axiom-free reports. The 144-file Lean/config scan finds only
  the existing explanatory `proof_wanted` comment. No new-module warnings.
  The checked seven-stack adapter serializes one intact query and the current
  dictionary in `6q + 4d + 6` steps, preserving unread input and the original
  header. Preparation puts the reversed body on its input stack within
  `10n + 7` steps in full source bits; the combined first-entry contract
  checks tail-first order. These are routine exit contracts: insertion
  invocation, updated-dictionary return, the seeded fold and full
  dense-renaming runtime remain pending.


- On 2026-10-30 all nine new routine-call/insertion-call audits pass, using
  only `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build`
  passes 2,486 jobs; all 785 nonempty reports use only those standard axioms,
  with five further axiom-free reports. The 146-file Lean/config scan finds
  only the existing explanatory `proof_wanted` comment. No new-module
  warnings. The complete checked insertion machine now runs with arbitrary
  unread input and original header retained; input/output alphabet conversion
  and ordered loading/return are charged. The call costs at most
  `P(N) + 8N + 12` in prepared tagged-pair length `N`, using the separate
  output-size bound `M ≤ N + 2`, and clears private stacks and caller scratch.
  Lifting the frame-input adapter into this caller layout, the seeded fold,
  malformed-input rejection and full dense-renaming runtime remain pending.

- On 2026-10-31 all eleven new right-extension/insertion-step audits pass.
  The stack-update, statement, step and repeated-run lemmas use only `propext`
  and `Quot.sound`; the routine-exit and six insertion-step audits additionally
  use `Classical.choice`. Full `lake build` passes 2,488 jobs; all 796 nonempty
  reports contain only those standard axioms, and five further reports are
  axiom-free. The 148-file Lean/config scan finds only the existing explanatory
  `proof_wanted` comment. The new modules have no warnings. The complete
  frame-to-updated-dictionary step costs at most `P(N) + 14N + 18`, preserving
  arbitrary unread input and the original header while clearing all workspace.
  Full-source preparation and the first tail-first insertion also compose in
  the same layout. Repeated folding, malformed-input rejection and full
  dense-renaming runtime remain pending.

- On 2026-11-01 all eleven `DictionaryFold` audits pass, using only
  `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build` passes
  2,489 jobs; all 807 nonempty reports use only those standard axioms, with
  five further axiom-free reports. The 149-file Lean/config scan finds only
  the existing explanatory `proof_wanted` comment. No new-module warnings.
  The checked loop consumes the isolated body with evolving dictionary costs,
  preserves the original header, and clears private stacks and scratch.
  Reversal/preparation gives tail-first `extend`, with `List.dedup` for an
  encoded empty seed. The bound `n * (Q(3n) + 1) + 10n + 8` uses the full
  source-plus-seed bit length and includes all loop tests and preparation.
  Canonical input loading, final header cleanup, standalone polynomial-time
  function packaging and full dense-renaming runtime remain pending.

- On 2026-11-04 all seven `DictionaryBuild` audits pass, using only
  `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build` passes
  2,490 jobs. Standalone framed dictionary construction now includes the
  one-step empty-seed initialization, header cleanup, empty workspace,
  canonical reset and halt. The polynomial `F(n + 1) + 2n + 2` charges all
  phases in original source bits. General tagged seeded construction,
  malformed-input rejection and full dense renaming remain pending.


- On 2026-11-04 the saved-schedule test adds eight `DictionaryExtend` audits,
  all using only `propext`, `Classical.choice`, and `Quot.sound`. Full
  `lake build` passes 2,491 jobs; all 822 nonempty axiom reports use only
  these standard axioms, with five further axiom-free reports. The 151-file
  Lean/config scan finds only the existing explanatory `proof_wanted` comment.
  There are no new-module warnings. Tagged source/seed loading takes exactly
  `3n + 3` steps; complete seeded construction has polynomial `F(n) + 5n + 4`
  in original tagged input length, including header cleanup, empty workspace,
  reset and halt. Arbitrary seed repetitions remain intact. Malformed-input
  rejection, formula traversal and full dense-renaming runtime remain pending.


- On 2026-11-04 the literal-variable increment adds ten audits. Nine use only
  `propext`, `Classical.choice`, and `Quot.sound`; `LiteralVariable.runSteps_le`
  uses only `propext` and `Quot.sound`. Full `lake build` passes 2,492 jobs;
  all 832 nonempty axiom reports use only the three standard axioms, with five
  further axiom-free reports. The 152-file Lean/config scan finds only the
  existing explanatory `proof_wanted` comment. No new/modified-module warnings.
  The four-stack adapter consumes one complete literal frame, emits its exact
  framed variable and preserves arbitrary unread-input/output suffixes. Its
  exact cost is `b + 3(b - 1) + 5` (natural subtraction), bounded by `2L + 3`
  in complete literal-frame bits, including canonical cleanup/reset/halt.
  Output size cannot grow. Clause/formula traversal and full dense renaming
  remain pending; this is an adapter result, not a new hardness transfer.

- On 2026-11-05 the isolated literal-body traversal adds eight audits. Seven
  use only `propext`, `Classical.choice`, and `Quot.sound`;
  `LiteralBody.output_length_le` uses only `propext` and `Quot.sound`.
  Full `lake build` passes 2,493 jobs. All 840 nonempty axiom reports use only
  these three standard axioms; five further reports are axiom-free. The
  153-file Lean/config scan finds only the existing explanatory
  `proof_wanted` comment. The new module has no warnings. Exact loop costs
  include one test per frame and a final empty test, bounded by `6B + 1` in
  original literal-body bits. Canonical reset/halt and empty workspace are
  checked; output size cannot grow. This consumes an isolated body and emits
  variables in reverse occurrence order. Count headers, trailing input,
  source-order restoration and full dense-renaming runtime remain separate.

- On 2026-11-07 the ordered literal-body increment adds eight audits. Seven
  use only `propext`, `Classical.choice`, and `Quot.sound`;
  `OrderedLiteralBody.output_length_le` uses only `propext` and `Quot.sound`.
  Full `lake build` passes 2,494 jobs. All 848 nonempty axiom reports use only
  these three standard axioms; five further reports are axiom-free. The
  154-file Lean/config scan finds only the existing explanatory
  `proof_wanted` comment. The new module has no warnings. The same four-stack
  machine now extracts variables in source order, with repetitions retained,
  no output growth, empty workspace, reset and halt. Exact execution charges
  extraction plus `6V + 3m + 3` for variable-body bits `V` and literal count
  `m`, bounded by `15B + 4` in source bits `B`. Counted clause/formula traversal,
  standalone body-encoding packaging, malformed-input rejection and full
  dense-renaming runtime remain separate; no new hardness transfer is claimed.


- On 2026-11-08 the counted literal-body increment adds nine audits, all using
  only `propext`, `Classical.choice`, and `Quot.sound`. Full `lake build`
  passes 2,495 jobs. All 857 nonempty reports use only those standard axioms;
  five further reports are axiom-free. The 155-file Lean/config scan finds
  only the pre-existing explanatory `proof_wanted` comment. The new module
  has no warnings. The five-stack routine consumes exactly the preloaded
  unary count of frames and preserves arbitrary unread input/output suffixes.
  It emits one variable frame per literal in reverse occurrence order,
  including repetitions and both signs of zero, with no output growth and
  empty count/workspace. Exact cost is the extraction sum plus `2m + 1`,
  bounded by `7B + 1` in consumed body bits, independently of suffix lengths.
  The empty clause consumes no input and takes one count test. Binary-header
  loading, source-order restoration with retained input, full formula traversal
  and standalone encoding packaging remain separate. No new hardness transfer
  is claimed.

- On 2026-11-09 the Boolean count-header and complete-clause increment adds
  ten audits, all using only `propext`, `Classical.choice`, `Quot.sound`.
  `CountHeader.natural_exits` loads the canonical framed binary count on the
  five-stack Boolean layout within `b * (5n + 8) + 3` steps. Its numeric-value
  dependence is explicit. `CountedClause.clause_exits` consumes that header
  and exactly its literal body, preserving arbitrary input/output suffixes,
  retaining repetitions in reverse occurrence order and clearing workspace.
  `count_le_body_length`, `runBound_le` and `clause_exitsLE` give the polynomial
  `N * (5N + 15) + 4` in the complete clause size. Output growth is ruled out
  separately. Targeted build and full `lake build` (2,497 jobs) pass; all 867
  nonempty project audits use only the same three axioms and five more are
  axiom-free. The 157-file Lean/config scan finds only the existing explanatory
  `proof_wanted` comment. Source-order restoration with retained input, full
  formula traversal, standalone packaging, malformed-input rejection, full
  dense renaming and new hardness transfer are not claimed.

- **2026-11-11 — source-order complete clauses with retained suffixes:**
  `OrderedClause.reverseStacks_update`, `reverseStmt_stepAux`, `reverse_step`
  and `reverse_run` check stack relocation using only `propext`, `Quot.sound`.
  `reverseRoutine_exits`, `restore_exits`, `clause_exits`, `runBound_eq`,
  `runBound_le`, `clause_exitsLE` and `output_length_le` additionally use
  `Classical.choice`. The six-stack routine extracts into an isolated buffer,
  then reverses its complete frames directly onto caller output. All variable
  occurrences return in source order, both caller suffixes survive and workspace
  clears. Restoration costs exactly `2V + 3m + 1`; the complete clause bound is
  `N * (5N + 20) + 5` in original encoded clause bits. Output size does not grow.
  Full `lake build` passed 2,498 jobs; all 878 nonempty axiom reports use only
  the three standard axioms and five reports are axiom-free. The 158-file
  Lean/config scan found only the existing explanatory `proof_wanted` comment;
  the new module has no warnings. Formula traversal, standalone packaging,
  malformed-input rejection, full dense renaming and new hardness transfer
  remain separate obligations.

- **2026-11-12 — counted full-formula traversal with global occurrence order:**
  The twelve new `CountedFormula` audits use only `propext`, `Classical.choice`,
  `Quot.sound`. `traversal_exits` consumes exactly a preloaded outer clause
  count, independent of each clause's literal counter, and emits the global
  reverse of `Formula.vars`. Empty clauses, repeated variables across clauses,
  both signs of zero and arbitrary caller suffixes are covered. The numeric
  outer count is bounded by clause-body bits; `traversalBound_le` gives
  `B * (5B + 21) + 1`. `moveCount_exits` charges `2m + 1` exact steps for
  isolating the loaded outer count. `formula_exitsLE` consumes the full
  canonical encoding within `N * (10N + 31) + 5` steps in original formula
  bits, with all count/work stacks empty. `formula_output_length_le` proves
  no size growth separately. Full `lake build` passed 2,499 jobs; all 890
  nonempty project reports use only the same three standard axioms and five
  more are axiom-free. The 159-file Lean/config scan finds only the existing
  explanatory `proof_wanted` comment. The new module builds without warnings.
  Global source-order restoration, the variable count header, standalone
  packaging, malformed-input rejection, full dense renaming and new hardness
  transfer remain separate obligations.
- **2026-11-13 — source-order complete formulas with retained suffixes:**
  `OrderedFormula.reverseStacks_update`, `reverseStmt_stepAux`, `reverse_step`
  and `reverse_run` use only `propext`, `Quot.sound`. The other eight new
  audits (`reverseRoutine_exits`, `restore_exits`, `formula_exits`,
  `runBound_eq`, `output_length_le`, `vars_length_le`, `runBound_le`,
  `formula_exitsLE`) additionally use `Classical.choice`. The seven-stack
  routine extracts the global reverse into an isolated buffer and reverses
  complete frames once directly onto caller output. It emits exactly the body
  of `Formula.vars`, preserving every occurrence and both arbitrary suffixes,
  with all workspace empty. Empty clauses and both signs of zero are covered.
  Restoration costs exactly `2V + 3m + 1`; total runtime is bounded by
  `N * (10N + 36) + 6` in complete original formula bits. Output size does
  not grow. Targeted build passed 1,457 jobs; full `lake build` passed 2,500
  jobs with no new-module warnings. All 902 nonempty project audits use only
  the three standard axioms; five further reports are axiom-free. The 160-file
  Lean/config scan finds only the existing explanatory `proof_wanted` comment.
  The total occurrence-count header, standalone encoding packaging,
  malformed-input rejection, full dense renaming and new hardness transfer
  remain separate obligations.

- **2026-11-14 — executable framed occurrence-count kernel:** all eleven new
  `UnaryCount` audits use only `propext`, `Classical.choice`, `Quot.sound`.
  The six-stack routine consumes an isolated mark stack, initializes a framed
  zero explicitly and updates the counter once per marker. Exact contracts
  charge successor, both counter-restoration transfers, every loop test and
  both final emission transfers. It emits the framed mark count above an
  arbitrary caller-output suffix and clears workspace. `header_length_le`
  bounds output by `2m + 1` bits; `runSteps_le` gives `m * (12m + 30) + 8` in the supplied
  unary input length. `outputsInTime` includes canonical reset and halt;
  `computableInPolyTime` packages raw Boolean-list length with framed natural
  output. Targeted build passed 1,286 jobs; full `lake build` passed 2,501
  jobs. All 913 nonempty project audits use only those standard axioms, and
  five reports are axiom-free. The 161-file Lean/config scan finds only the
  existing explanatory `proof_wanted` comment. The new module has no warnings.
  Collecting one mark per complete variable frame, composing the header with
  source-order formula output, and full dense renaming remain separate.

- **2026-11-16 Sydney — source-order formula variables with occurrence marks:**
  all eight new `MarkedFormula` audits use only `propext`, `Classical.choice`,
  `Quot.sound`. `moveFrame_exits` charges a separate unary mark push after
  each complete frame move. `restore_exits` retains caller input, both count
  stacks, output and previous marks, and costs exactly `2V + 4m + 1`.
  `formula_exits` produces the source-order variable body and exactly one
  mark per occurrence, clearing all other workspace. The complete bound
  is `N * (10N + 37) + 6`; `output_lengths_le` separately bounds body and
  marks by original formula bits. Targeted build passed 1,458 jobs; final
  full `lake build` passed 2,502 jobs with no new-module warnings. All 921
  nonempty project audits use only the three standard axioms; five more are
  axiom-free. The 162-file Lean/config scan finds only the existing
  explanatory `proof_wanted` comment. Binary-header assembly, standalone
  formula conversion, malformed-input rejection, full dense renaming and
  new hardness transfer remain separate obligations.

- **2026-11-17 Sydney — complete framed formula-variable conversion:**
  `FormulaVariables.headerStacks_update`, `headerStmt_stepAux`, `header_step`
  and `header_run` use only `propext`, `Quot.sound`. The other eight new
  audits additionally use `Classical.choice`. `headerRoutine_exits` preserves
  the exact unary-count runtime on the extraction layout; `header_exits`
  retains arbitrary input and unused outer-counter contents. `formula_exits`
  produces the full `BinaryNatLists.encodeNatList formula.vars` with source
  order, all occurrences, both arbitrary suffixes and empty workspace.
  `runBound_le` / `formula_exitsLE` give `N * (22N + 67) + 14`; output uses
  at most `3N + 1` bits. `outputsInTime` and `computableInPolyTime` package
  standalone binary-CNF to framed-list conversion, including reset and halt.
  Targeted build passed 1,461 jobs; final full `lake build` passed 2,503 jobs,
  without new-module warnings. All 933 nonempty project reports use only the
  three standard axioms; five reports are axiom-free. The 163-file source
  scan finds only the existing explanatory `proof_wanted` comment.
  Dictionary composition, malformed-input rejection, full dense renaming and
  new hardness transfer remain separate obligations.

- **2026-11-17 UTC — polynomial-time formula dictionaries with retained source:**
  the three new `FormulaDictionary` audits for `computableInPolyTime`,
  `prepare_encode_length_le` and `preservingComputableInPolyTime` use only
  `propext`, `Classical.choice`, `Quot.sound`. `prepare_formula`,
  `prepare_dictionary_nodup` and `lookup_prepare` are axiom-free. The composed
  finite TM2 computes exactly the existing dense-renaming dictionary from
  binary CNF; checked input duplication and pair-left execution also return
  the unchanged source formula. All runtime costs use the original encoded
  input length. The separate size theorem gives `4N + 1` tagged symbols.
  First targeted build passed 1,489 jobs without new-module warnings; full
  `lake build` passed 2,504 jobs. All 936 nonempty project audits use only the
  three standard axioms, and eight reports are axiom-free. The 164-file
  Lean/config scan finds only the existing explanatory `proof_wanted` comment.
  Repeated lookup during formula traversal, full dense renaming,
  malformed-input rejection and new hardness transfer remain separate.


- **2026-11-18 UTC — literal lookup with retained source and context:**
  all twelve new `LiteralDictionary` audits pass. The three machine witnesses,
  lookup/absence and range contracts, and three size bounds use only `propext`,
  `Classical.choice`, `Quot.sound`. `retain_source`, `lookup_denseIndex` and
  `retained_rename` are axiom-free. The unary lookup uses the exact packed
  literal frame and complete framed dictionary; preservation starts from one
  input and charges duplication. The context wrapper retains independently
  encoded caller data, with all pair transfers charged in total input length.
  Separate output bounds are `N` for the index and `2N` with retention/context.
  Targeted build passed 1,334 jobs without new-module warnings; full
  `lake build` passed 2,505 jobs. All 945 nonempty project audits use only the
  three standard axioms; eleven reports are axiom-free. The 165-file Lean/config
  scan finds only the existing explanatory `proof_wanted` comment. This does
  not yet emit a renamed literal or consume a literal from an arbitrary raw
  CNF suffix; those adapters, repeated traversal and full dense renaming remain
  pending. No new hardness-transfer result is claimed.


- **2026-11-19 UTC (20 November Sydney) — unary literal emission.**
  The two-stack postprocessor drains the tagged retained lookup wire and
  emits the original polarity followed by exactly the computed number of
  marks. The composed machine charges lookup, transfers and assembly in
  the original tagged input length. All nine new axiom reports were checked.
  Eight use only `propext`, `Classical.choice` and `Quot.sound`.
  `LiteralRename.rename_dense` is axiom-free. Targeted build passed 1,335
  jobs and full build passed 2,506 jobs. The 965 project audit reports use
  only those three standard axioms, including 12 axiom-free reports.
  The 166-file source scan found only the historical `proof_wanted` comment.


- **2026-11-20 UTC — one packed frame with a reusable dictionary.**
  `LiteralRenameStep.load_exits`, `routine_exits`, `bounded_exits`,
  `literal_exits` and `clause_head_exits` all report only `propext`,
  `Classical.choice` and `Quot.sound`. Full `lake build` passed 2,507 jobs.
  All 970 project audits passed, including 12 axiom-free reports. The only
  unfinished-proof scan match in 167 Lean files was the historical
  `proof_wanted` comment in `PolytimeReduction.lean`.

- **2026-11-21 UTC (22 November Sydney) — counted dense clause renaming.**
  `ClauseRename.empty_exits`, `clause_exits` and `dense_clause_exits` all
  report only `propext`, `Classical.choice` and `Quot.sound`. Full
  `lake build` passed 2,508 jobs. All 973 axiom reports use only those
  standard axioms, including 12 axiom-free results. The 168-file Lean scan
  found only the historical `proof_wanted` comment in `PolytimeReduction.lean`.

- **2026-11-22 UTC — dense renaming from a binary clause header.**
  `Routines.StackMap.exits` and `FramedClauseRename.header_exits`,
  `empty_exits`, `clause_exits` and `dense_clause_exits` report only
  `propext`, `Classical.choice` and `Quot.sound`. Full `lake build` passed
  2,510 jobs. All 978 audit reports passed, including 12 axiom-free reports.
  The scan of 170 Lean files found only the historical `proof_wanted` comment
  in `PolytimeReduction.lean`.

- **2026-11-23 UTC — dense renaming of a counted list of framed clauses.**
  `ClauseListRename.empty_exits`, `empty_clauses_exits`, `clauses_exits`
  and `dense_clauses_exits` report only `propext`, `Classical.choice`
  and `Quot.sound`. Full `lake build` passed 2,511 jobs. All 982 audit
  reports passed, including 12 axiom-free reports. The scan of 171 Lean
  files found only the historical `proof_wanted` comment in
  `PolytimeReduction.lean:43`.

- **2026-11-24 UTC — dense renaming from the formula's binary clause count.**
  `FramedClauseRename.zero_header_exits` and `FramedFormulaRename.header_exits`,
  `empty_exits`, `formula_exits` and `dense_formula_exits` report only
  `propext`, `Classical.choice` and `Quot.sound`. Full `lake build` passed
  2,512 jobs. All 987 axiom reports passed, including 12 axiom-free results.
  The 172-file Lean source/config scan found only the historical
  `proof_wanted` comment in `PolytimeReduction.lean:43`.

- **2026-11-25 UTC (26 November Sydney) — source-order dense unary output.**
  `OrderedFormulaRename.restore_exits`, `empty_exits`, `formula_exits` and
  `dense_formula_exits` use only `propext`, `Classical.choice` and
  `Quot.sound`. Full `lake build` passed 2,513 jobs. All 991 axiom reports
  passed, including 12 axiom-free results. The 173-file source/config scan
  found only the historical `proof_wanted` comment at
  `PolytimeReduction.lean:43`.

- **2026-11-26 UTC — tagged dictionary/formula loading.**
  `TaggedFormulaRename.load_exits`, `prepared_load_exits`, `formula_exits`
  and `dense_formula_exits` use only `propext`, `Classical.choice` and
  `Quot.sound`. Full `lake build` passed 2,514 jobs. All 995 axiom reports
  passed, including 12 axiom-free results. The 174-file source/config scan
  found only the historical `proof_wanted` comment at `PolytimeReduction.lean:43`.

- **2026-11-27 UTC — standalone binary-to-unary dense renaming.**
  The six `DenseFormulaRename` audit entries for `cleanup_exits`,
  `output_length_le`, `routine_exits`, `outputsInTime`, `pairComputableInPolyTime`
  and `computableInPolyTime` depend only on `propext`, `Classical.choice`
  and `Quot.sound`. Full `lake build` passed 2,515 jobs. The 1,001 axiom
  reports include 12 axiom-free results. Scanning 175 project Lean files
  found one historical `proof_wanted` comment at `PolytimeReduction.lean:43`.

- **2026-11-28 UTC (29 November Sydney) — reductions between binary and unary CNF.**
  The three `DenseFormulaRename` reductions and the general and width-three
  `BinaryConvert` exact-width reductions report only `propext`,
  `Classical.choice` and `Quot.sound`. Full `lake build` passed 2,515 jobs.
  All 1,006 audit queries matched their reports, including 12 axiom-free
  results. The scan of 175 project Lean files found only the historical
  `proof_wanted` comment at `PolytimeReduction.lean:43`.

- **2026-11-29 UTC — strict natural-frame decoding on raw bits.**
  `BinaryNatLists.readFrame_eq_some_iff` uses `propext` and `Quot.sound`.
  `canonicalPayload_iff`, `decodeCanonicalNatPrefix_eq_some_iff`,
  `decodeCanonicalNatPrefix_eq_none_iff` and
  `decodeCanonicalNatPrefix_rest_length_lt` also use `Classical.choice`.
  Full `lake build` passed 2,516 jobs. All 1,011 axiom queries matched
  their reports, including 12 axiom-free results. Scanning 176 project
  Lean files found only the historical `proof_wanted` comment at
  `PolytimeReduction.lean:43`.

- **2026-11-30 UTC — strict counted natural lists.**
  `BinaryNatLists.decodeCountedBody_of_length_lt` uses only `propext`.
  `decodeCountedBody_eq_some_iff` also uses `Quot.sound`. The success,
  rejection and strict-progress theorems for `decodeCanonicalNatListPrefix`
  use `propext`, `Classical.choice` and `Quot.sound`. The full build passed
  2,517 jobs. All 1,016 audit reports matched, including 12 axiom-free
  declarations. The 177-file scan found the historical `proof_wanted`
  comment in `PolytimeReduction.lean`.

- **2026-12-01 UTC (2 December Sydney) — strict whole-formula decoding.**
  `Literal.toNat_ofNat` and `Formula.toNatLists_ofNatLists` use only
  `propext` and `Quot.sound`. The success theorems for
  `BinaryNatLists.decodeCountedPrefix` and `decodeCanonicalListsPrefix`,
  and the success and rejection theorems for `Formula.decodeCanonical`,
  also use `Classical.choice`. Full `lake build` passed 2,518 jobs. All
  1,022 axiom queries matched their reports, including 12 axiom-free
  declarations. The 178-file project scan found only the historical
  `proof_wanted` comment in `PolytimeReduction.lean`.

- **2026-12-02 UTC — finite TM2 recognition of one raw natural frame.**
  `CanonicalNatFrame.frame_exits`, `natural_exits` and `raw_exits` use
  `propext`, `Classical.choice` and `Quot.sound`. The raw-input time bound
  `steps_le` uses `propext` and `Quot.sound`. Full `lake build` passed
  2,519 jobs. All 1,026 axiom reports matched their queries, including
  12 axiom-free declarations. The 179-file Lean/config scan found only the
  existing explanatory `proof_wanted` comment in `PolytimeReduction.lean`.

- **2026-12-03 UTC (4 December Sydney) — retaining a validated binary count.**
  `BinaryNatLists.split_frame_header` and `readUnary_unterminated` use only
  `propext`. `CountHeader.readBits_prefix_exits` and the retaining loader's
  `frame_exits`, `natural_exits` and `raw_exits` use `propext`,
  `Classical.choice` and `Quot.sound`. Its raw time bound `steps_le` uses
  `propext` and `Quot.sound`. Full build passed 2,520 jobs. All 1,033 axiom
  reports matched, including 12 axiom-free results. The 180-file Lean/config
  scan found only the existing `proof_wanted` comment in `PolytimeReduction.lean`.

- **2026-12-04 UTC (5 December Sydney) — checking the count against actual body bits.**
  `BinaryNatLists.decodeBoundedCountPrefix_eq_some_iff`, `CountFits.checkBody_exits`
  and `CountFits.raw_exits` use `propext`, `Classical.choice` and `Quot.sound`.
  `CountFits.steps_le` uses `propext` and `Quot.sound`. Full `lake build` passed
  2,521 jobs. All 1,037 audit reports matched their queries, including 12
  axiom-free declarations. Scanning 181 project Lean files found only the
  existing `proof_wanted` comment in `PolytimeReduction.lean`.

- **2026-12-05 UTC (6 December Sydney) — recognizing a counted list on raw bits.**
  `BinaryNatLists.decodeCanonicalNatListPrefix_eq_bounded` uses `propext`
  and `Quot.sound`. The four `CountedNatEntries` audits
  (`inspect_eq_true_iff`, `inspect_eq_decode`, `raw_exits`, `fromDigits_exits`)
  and the three `CanonicalNatList` audits (`inspect_eq_decode`, `steps_le`,
  `raw_exits`) use `propext`, `Classical.choice` and `Quot.sound`.
  Full `lake build` passed 2,523 jobs. All 1,045 axiom queries matched their
  reports, including 12 axiom-free declarations. The 183-file Lean source
  scan found only the explanatory `proof_wanted` comment at
  `PolytimeReduction.lean:43`.

- **2026-12-06 UTC (7 December Sydney) — recognizing a counted row body.**
  The four `CanonicalRowBody` audits for `inspect_eq_true_iff`, `inspect_eq_decode`,
  `raw_exits` and `bounded_exits` report only `propext`, `Classical.choice`
  and `Quot.sound`. Full `lake build` passed 2,524 jobs. All 1,049 axiom
  reports matched their queries, with 12 axiom-free. The scan of 184 Lean
  files found only the explanatory `proof_wanted` comment in `PolytimeReduction.lean`.

- **2026-12-07 UTC (8 December Sydney) — complete binary CNF validation on arbitrary bits.**
  `BinaryNatLists.decodeCountedPrefix_eq_bounded` uses `propext` and `Quot.sound`.
  The four `CanonicalCNF` audits for `inspect_eq_decode`, `prefix_exits`,
  `accepts_iff` and `raw_exits` use `propext`, `Classical.choice` and
  `Quot.sound`. Full `lake build` passed 2,525 jobs. All 1,054 queries
  matched their reports, including 12 axiom-free results. The 185-file Lean
  scan found only the existing `proof_wanted` comment in `PolytimeReduction.lean`.

- **2026-12-08 UTC (9 December Sydney) — a standalone decider for binary CNF syntax.**
  The five `CanonicalCNF` audits for `inspect_suffix`, `cleanup_exits`,
  `outputsInTime`, `computableInPolyTime` and `language_inP` report only
  `propext`, `Classical.choice` and `Quot.sound`. Full `lake build` passed
  2,526 jobs. All 1,059 reports matched their queries, including 12
  axiom-free results. The 186-file source scan found only the existing
  explanatory `proof_wanted` comment in `PolytimeReduction.lean`.

- **2026-12-09 UTC (10 December Sydney) — total raw-to-typed binary CNF adapter.**
  The audit covers `CanonicalCNF.standalone_exits` and seven `RawCNF`
  declarations for decoding, malformed input, satisfiability, bit output
  and the polynomial-time machine. All eight report only `propext`,
  `Classical.choice` and `Quot.sound`. Full `lake build` passed 2,527 jobs.
  All 1,067 axiom reports matched their queries, including 12 axiom-free
  results. The 187-file source scan found only the existing explanatory
  `proof_wanted` comment at `PolytimeReduction.lean:43`.

- **2026-12-23 UTC — paired-range unary intermediate.** All four
  `CNFPairedUnarySize` queries above report only `propext`, `Classical.choice`
  and `Quot.sound`. The full build passed 2,541 jobs. All 1,147 axiom reports
  matched their queries, including 12 axiom-free reports. The scan of 201
  Lean/configuration files found only the existing explanatory `proof_wanted`
  comment at `PolytimeReduction.lean:43`.

- **2026-12-24 UTC (25 December Sydney) — dense-renaming halting steps.**
  The new separate-output-stack lemma and the three dense-renaming bounds
  each report only `propext`, `Classical.choice` and `Quot.sound`.
  Full `lake build` passed 2,542 jobs. All 1,151 axiom reports matched
  their queries, including 12 axiom-free reports. The 202-file Lean and
  configuration scan found only the existing explanatory `proof_wanted`
  comment in `PolytimeReduction.lean` at line 43.

- **2026-12-25 UTC (26 December Sydney) — an even width exceeding each affine step budget.**
  The audits for `Formula.encode_positivePairedRange_length_le`,
  `Formula.exists_positivePairedRange_unary_length_gt_affine` and
  `DenseFormulaRename.exists_positivePairedRange_steps_gt_affine` report
  only `propext`, `Classical.choice` and `Quot.sound`. The full build passed
  2,542 jobs. All 1,154 axiom reports matched their queries, including 12
  axiom-free reports. The 202-file Lean and configuration scan found only
  the existing explanatory `proof_wanted` comment at `PolytimeReduction.lean:43`.

- **2026-12-26 UTC (27 December Sydney) — all paired widths beyond the threshold.**
  `Formula.positivePairedRange_unary_length_gt_affine_of_width` and
  `DenseFormulaRename.positivePairedRange_steps_gt_affine_of_width` use
  only `propext`, `Classical.choice` and `Quot.sound`. Full `lake build`
  passed 2,542 jobs. All 1,156 axiom reports matched their queries,
  including 12 axiom-free reports. The scan of 202 Lean and Lake files
  found only the explanatory `proof_wanted` comment at
  `PolytimeReduction.lean:43`.

- **2026-12-27 UTC (28 December Sydney) — paired widths within a bit budget.**
  The four binary input-length declarations above each use only `propext`,
  `Classical.choice` and `Quot.sound`. The full build passed 2,542 jobs,
  and all 1,160 audit reports matched their queries, including 12 axiom-free
  reports. The 202-file source scan found only the existing explanatory
  `proof_wanted` comment at `PolytimeReduction.lean:43`.

- **2026-12-28 UTC (29 December Sydney) — dense unary renaming time in a supplied budget.**
  `DenseFormulaRename.exists_positivePairedRange_steps_gt_affine_in_budget`
  uses only `propext`, `Classical.choice` and `Quot.sound`. Full `lake build`
  passed 2,542 jobs. All 1,161 audit reports matched their queries, including
  12 axiom-free reports. The 202-file Lean scan found only the existing
  `proof_wanted` comment at `PolytimeReduction.lean:43`.

- **2026-12-29 UTC (30 December Sydney) — squared step bound in a supplied budget.**
  `DenseFormulaRename.positivePairedRange_steps_lower_of_budget` and
  `DenseFormulaRename.exists_positivePairedRange_steps_lower_in_budget`
  use only `propext`, `Classical.choice` and `Quot.sound`. Full `lake build`
  passed 2,542 jobs. All 1,163 audit reports matched their queries, including
  12 axiom-free reports. The 202-file source scan found only the existing
  `proof_wanted` comment at `PolytimeReduction.lean:43`.

- **2026-12-30 UTC (31 December Sydney) — full budget squared for dense unary renaming.**
  Both binary budget declarations, the unary output bound and
  `DenseFormulaRename.exists_positivePairedRange_steps_lower_in_budget_unshifted`
  use only `propext`, `Classical.choice` and `Quot.sound`. Full `lake build`
  passed 2,542 jobs. All 1,167 audit reports matched their queries, including
  12 axiom-free reports. The 202-file source scan found only the existing
  explanatory `proof_wanted` comment at `PolytimeReduction.lean:43`.

- **2027-01-01 UTC (2 January Sydney) — both unary transfers in the raw exact-three machine.**
  `Chain.unary_chain_length` and `Chain.unary_chainThree_singleton_length`
  depend only on `propext`. The paired size bound and all three new
  `RawCNF` step bounds use only `propext`, `Classical.choice` and `Quot.sound`.
  Full `lake build` passed 2,545 jobs. All 1,178 reports matched their
  queries, including 12 axiom-free reports. The 205-file scan found only
  the existing `proof_wanted` comment at `PolytimeReduction.lean:43`.
