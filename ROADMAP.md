# Roadmap

## Milestone 0: reduction core

- Define typed languages as predicates.
- Define semantic many-one reductions.
- Prove identity and composition.
- Bind polynomial reductions to mathlib `FinEncoding` and
  `TM2ComputableInPolyTime`.
- Prove polynomial-time identity.
- Prove a composition constructor from an explicit machine witness.

## Milestone 1: polynomial-time composition

- Audit mathlib's `FinTM2` and `TM2ComputableInPolyTime` APIs.
- Implement sequential composition of two finite machines.
- Prove the composed machine computes function composition.
- Construct and bound a polynomial runtime.
- Replace the current explicit-witness composition boundary with a closed
  `PolytimeManyOneReduction.comp`.
- Prepare the generally useful machine-composition result for upstreaming.

## Milestone 2: complexity classes

- Define encoded decision languages.
- Define deterministic polynomial-time decidability.
- Define verifier-based NP with an explicit polynomial certificate bound.
- Prove closure and transport lemmas required by reductions.
- Define NP-hardness and NP-completeness.
- Prove that polynomial reductions preserve membership in P and NP where
  appropriate.

## Milestone 3: satisfiability languages

SAT and exact 3-SAT NP membership are now complete through the routine-based
verifiers in Milestone 4. The component-machine sequence below records the
earlier alternative implementation; its remaining assembly is not a blocker
for those membership results.

- Define Boolean variables, literals, clauses, CNF formulas, and assignments.
- Preserve repeated literals and clauses in the base syntax.
- Define SAT and exact `k`-SAT as encoded languages.
- Implement and verify normalization between useful formula conventions.
  At-most-three to exact-three padding now has checked semantics and a linear
  encoded-output bound in `CNFNormalization`; its standalone TM2 runtime
  remains pending. The arbitrary-width SAT transformation is complete through
  `ChainMachine` in Milestone 4.
- Prove exact 3-SAT belongs to NP.
  Finite certificates and their bit bound are checked. `BinaryEqualityMachine`
  now supplies a linear-time equality kernel on separate Boolean stacks;
  `PreservingBinaryEqualityMachine` adds query restoration with an exact
  linear runtime. `FrameExtractionMachine` now extracts one framed value in
  original bit order, preserving the query and remaining input with exact
  linear runtime. `FrameComparisonMachine` now connects both kernels under
  one finite dispatcher, with exact summed runtime and preserved query and
  unread suffix. `CertificateCountMachine` now loads the outer framed binary
  list count onto a dedicated stack and selects the zero/nonzero continuation
  without consuming it, with exact linear runtime. `CertificateComparisonMachine`
  now lifts framed comparison into that same seven-stack layout with unchanged
  exact cost, retaining the count, query, and unread suffixes. Its list-head
  interface preserves every remaining frame, including repetitions.
  `CertificatePredecessorMachine` now consumes the retained count and writes
  its saturated predecessor onto `candidate` in at most `2b + 3` steps for
  `b` count bits, preserving query, unread input, the `count` stack, and output.
  `CertificateCountTransferMachine` now transfers that result through scratch
  back to `remaining` in original order in exactly `2p + 2` steps for `p`
  result bits, bounded by `2b + 2`. `CertificateDecrementMachine` now combines
  predecessor execution and ordered transfer under one finite dispatcher,
  proving in-place saturated decrement in at most `4b + 5` steps while
  retaining all traversal data. `CertificateStepMachine` now connects framed
  comparison to in-place decrement under one finite dispatcher with exact
  summed cost bounded by `2q + 2f + 4b + 8` for query/frame/count bit lengths.
  It retains equality on output, preserves the query and unread frames,
  and restores the exact tail count after one certificate entry.
  `CertificateMembershipStepMachine` now ORs each equality bit with the
  supplied prior accumulator at that continuation in one further step,
  bounding the combined run by `2q + 2f + 4b + 9` while preserving the query,
  exact tail count, unread frames, and output suffix. `CertificateMembershipLoopMachine`
  now repeats that step under finite count-controlled dispatch, proving exact
  execution over the complete canonical body and membership-accumulator semantics.
  It preserves the query and suffixes, consumes repetitions, and has bit-runtime
  bound `F * (2q + 4F + 11) + 2F + 1` for query/body bit lengths `q`/`F`.
  `CertificateMembershipMachine` now connects header extraction and false
  accumulator initialization to that loop under one finite dispatcher. It
  consumes the complete encoded certificate with exact summed cost, bounded
  by `N * (2q + 4N + 16) + 4` in query/full-certificate bit lengths `q`/`N`.
  `SerializedMembershipMachine` now loads a leading framed query and enters
  membership under one finite dispatcher, proving exact summed execution and
  bound `M * (4M + 19) + 7` in complete serialized input bits `M`. The query
  and input/output suffixes survive; count/work stacks finish empty.
  `CanonicalMembershipMachine` now drains the retained query and halts with
  initial control and every non-output stack empty. `outputsInTime` supplies
  canonical list output with bound `M * (4M + 20) + 9`, including cleanup and
  the final halt. `MembershipComputable` now proves the framed `Nat × List Nat`
  encoding round trip and packages this same machine as
  `CanonicalMembership.computableInPolyTime`, with polynomial
  `X * (4 * X + 20) + 9`. `BooleanCopyMachine` now restores a separately
  supplied certificate and provides an ordered working copy in exactly
  `2N + 2` steps for full certificate bit length `N`, preserving a target
  suffix and emptying scratch. `PreservingMembershipMachine` now connects
  copying and membership under one eight-stack dispatcher, preserving the
  complete backup, query, and input/output suffixes. Exact cost is copying
  plus one entry step plus membership, bounded by `N * (2q + 4N + 18) + 7`.
  `ReusableMembershipMachine` now loads one framed query, performs this lookup,
  and drains the query under one finite dispatcher. `whole_query` retains the
  complete backup and unread input/output suffixes, with query/count/work
  stacks empty at a live continuation. Exact execution is bounded by
  `N * (2q + 4N + 18) + 4q + 12` in raw query/full-certificate bit lengths.
  `QueryMembershipMachine` now adds a separate outer query-count stack;
  `lift_run` and `whole_query` preserve it with exactly the same lookup cost.
  `list_head` retains the original outer count and all unread query frames,
  including repetitions. `QueryMembershipStepMachine` now connects lookup to
  outer decrement under one finite dispatcher, preserving backup, both suffixes,
  and the empty inner count/workspace. `list_head` restores the exact tail count;
  `whole_query` proves the exact sum including one entry step, bounded by
  `N * (2q + 4N + 18) + 4q + 4b + 18` for raw query/full-certificate/outer-count
  bit lengths `q`/`N`/`b`. `QueryMembershipLoopMachine` now repeats this step
  under finite count-controlled dispatch. `whole_list` consumes the complete
  canonical query body, preserves the certificate and both suffixes, emits
  membership bits in reverse query order, and empties count/workspace stacks.
  Exact `runSteps` counts every peek and return; the bit bound is
  `Q * (N * (2Q + 4N + 18) + 8Q + 20) + 1` in framed query-body/full-certificate
  bits `Q`/`N`. `EncodedQueryMembershipMachine` now loads the outer header
  and enters this loop in the extractor's final step. `whole_list` consumes
  the full canonical query encoding while retaining the certificate and both
  suffixes, with exact summed cost bounded by
  `M * (N * (2M + 4N + 18) + 8M + 23) + 4` in full framed query-list and
  certificate bits `M`/`N`. `SerializedQueryMembershipMachine` now loads a
  leading outer frame containing the complete certificate and enters that
  dispatcher in its final extraction step. `whole_input` consumes the serialized
  certificate and query list with initially empty backup/count/workspace,
  preserves the loaded certificate and both suffixes, and emits all membership
  bits in reverse query order. Exact summed execution is bounded by
  `S * (S * (2S + 18) + 8S + 26) + 7` in complete serialized bits `S`.
  `CanonicalQueryMembershipMachine` now drains the retained backup, resets
  control, and halts with every non-output stack empty. `whole_input` proves
  exact combined execution; `outputsInTime` gives canonical reverse membership
  output within `S * (S * (2S + 18) + 8S + 27) + 9` steps, including cleanup
  entry and the final halt. `QueryMembershipComputable` now proves the
  serialized `List Nat × List Nat` encoding round trip and exact bit length,
  and packages this machine as `CanonicalQueryMembership.computableInPolyTime`
  with raw Boolean-list output and polynomial
  `X * (X * (2 * X + 18) + 8 * X + 27) + 9`. Separate semantic lemmas retain
  one bit per query occurrence and identify reverse query order. This witness
  uses `FramedNatListQueries.finEncoding`; a conversion from the verifier's
  tagged pair encoding, serialized literal/formula evaluation, and exact-width
  checking remain to be assembled in a polynomial-time TM2 verifier.
  `LiteralEvaluationMachine` now retains a supplied negative-polarity bit
  through reusable framed lookup and applies conditional negation in one
  counted step. `whole_literal` proves agreement with `CNF.Literal.eval`
  under `Certificate.assignment`, with preserved backup and suffixes, empty
  workspace, and bound `N * (2q + 4N + 18) + 4q + 13` in raw variable bits
  `q` and full certificate bits `N`. `PackedLiteralMachine` now extracts the
  even/odd literal code and splits its low bit into finite control on five
  Boolean stacks. `head_encode_toNat` / `tail_encode_toNat` cover both signs
  and positive zero's empty payload. `whole_literal` preserves the unread
  input and arbitrary query contents, exposing the raw variable and emptying
  both work stacks in exactly `3b + 4` steps for packed payload bits `b`,
  bounded by `2L + 2` in the full literal frame length `L`.
  `PackedLiteralEvaluationMachine` now connects this loader directly to raw
  lookup, query cleanup, and sign application. `whole_literal` consumes the
  actual encoded literal, agrees with `CNF.Literal.eval`, preserves the full
  certificate and both suffixes, and clears workspace. Exact summed cost
  includes the one-step loader-to-evaluation transition; the complete-frame
  bound is `N * (2L + 4N + 18) + 2L + 13`. Backup remains preloaded and the
  final live continuation halt is excluded. `ClauseEvaluationStepMachine`
  now combines the leading literal value and supplied clause accumulator in
  one further step, preserving the certificate and both suffixes and clearing
  workspace. `whole_literal_append` identifies the result as the value of the
  processed clause with this literal appended. The complete-frame bound is
  `N * (2L + 4N + 18) + 2L + 14`. `ClauseLiteralMachine` now embeds this
  accumulation on nine Boolean stacks, preserving an independent outer literal
  count with unchanged exact cost. `clause_head` retains all unread frames and
  the original count; `clause_head_append` gives processed-prefix semantics.
  Outer decrement, repeated clause traversal, exact-width checking, and full
  verifier assembly remain pending.

## Milestone 4: Cook--Levin

- Select and document the verifier-machine normal form. Done: mathlib
  `FinTM2` with `TM2ComputableInPolyTime` over Boolean-string certificates.
- Encode bounded accepting computations as Boolean constraints. Done:
  `MachineTableau.Params.localSystem` and `Instance.tableau`.
- Prove local consistency is equivalent to a valid accepting computation.
  Done: `Tableau.LocalSystem.satisfiable_iff`, `CookLevin.accepts_iff_sat`.
- Implement the formula generator. Done: `TableauStacks.generator`,
  `generator_exits`, `CookLevin.machine_outputsInTime` (unary-index CNF).
- Prove its output size and runtime polynomial. Done:
  `Instance.generatorCost_le`, `CookLevin.computableInPolyTime`.
- Derive SAT NP-hardness and NP-completeness. Hardness done for both
  encodings: `CookLevin.encodedUnarySAT_NPHard`,
  `BinaryConvert.encodedSAT_NPHard`; NP-completeness:
  `SatVerify.encodedSAT_NPComplete`.
- Derive exact 3-SAT NP-completeness through a checked polynomial reduction.
  Done: the chain reduction `ChainMachine.reduction`, the re-encoding
  `BinaryConvert.exactThreeReduction`, and
  `ExactThreeVerify.encodedExactThreeSAT_NPComplete`.

## Milestone 5: downstream adapters

- Supply dense variable renaming for binary instances whose downstream
  constructions depend on variable indices. Semantic and output-size layers
  are checked in `CNFRenaming`: `Formula.denseRename` preserves satisfiability,
  exact widths, and all occurrences; variables occupy exactly the dictionary
  index range, below the original binary input length `n`. Its unary output
  has at most `n * (n + 1)` symbols. `FirstMatch.firstMemberComputableInPolyTime`
  now supplies serialized first-member lookup with unary output; singleton
  queries give `List.idxOf` and agree with `denseIndex`. Its comparison
  postprocessor takes exactly `3m + 2` steps for `m` bits.
  `DictionaryLookup.computableInPolyTime` now packages direct `(query, dictionary)`
  lookup under `FramedNatLookup.finEncoding`, reusing the identical machine
  and polynomial; the decoder checks singleton shape and stream exhaustion,
  and the unary result size is bounded by the full input bit length.
  `PairDuplication.computableInPolyTime` now duplicates any finitely encoded
  input into its tagged pair in exactly `6n + 3` TM2 steps, including cleanup
  and halt, without requiring a nonempty alphabet. Its checked composition
  `retainInputComputableInPolyTime` computes `(f a, a)` from a single input;
  `DictionaryLookup.preservingComputableInPolyTime` returns the unary lookup
  result alongside the original query and dictionary, polynomial in the
  original input bits. `DictionaryLookupEncoding.computableInPolyTime` now
  converts the tagged pair of `FramedNat` and `FramedNatList` into the lookup
  encoding in exactly `3q + 2d + 8` steps for the complete component bit
  lengths, bounded by `3n + 8` in tagged input length `n = q + d`.
  `lookupComputableInPolyTime` and `preservingLookupComputableInPolyTime`
  compose conversion, lookup, and original tagged-input retention with all
  costs charged. `FramedSucc.routine_exits` now supplies exact framed-count
  successor in `2b + 2b' + 4` steps, bounded by `2L + 4` in consumed frame
  length `L`, while preserving unread input and output suffixes.
  `listCount_exits` retains all dictionary entry frames while emitting the
  incremented header separately; `computableInPolyTime` packages standalone
  framed successor with polynomial `2X + 4`. `Routines.extend_exits` now lifts
  any routine into a larger stack layout, preserving arbitrary extra contents
  with unchanged exact cost. `FramedListCons.routine_exits` uses this to
  assemble the full encoding of `x :: xs` from separately supplied query and
  dictionary stacks, retaining all occurrences and clearing workspace.
  `runSteps_le` bounds header update and all six transfers by `6(q + d) + 18`
  in complete component bit lengths. `TaggedFramedListCons.load_exits` now
  loads a single tagged pair into these stacks in exactly `3n + 3` steps,
  reusing count/work for the reversed components and restoring each once.
  `routine_exits` composes loading and cons; `outputsInTime` includes canonical
  reset and halt; `computableInPolyTime` packages `(x, xs) ↦ x :: xs` with
  polynomial `9X + 21` in original tagged input length `n = q + d`.
  `DictionaryConstruction.insert_eq_lookup` now connects conditional cons to
  the lookup's absence sentinel. `extend_eq_dedup_append` and `build_eq_dedup`
  prove that tail-first insertion gives the required rightmost-occurrence
  dictionary; `suffix_extend` preserves an arbitrary seed verbatim.
  `build_encode_length_le` proves that framed dictionary construction cannot
  enlarge the input, including its binary count header;
  `Formula.variableDictionary_encode_length_le` bounds the auxiliary
  dictionary by `3n + 1` bits in original formula size. These are executable
  semantics and output-size results. `TaggedMembership.computableInPolyTime`
  now erases the canonical pair tags in exactly `4n + 2` steps with no output
  size growth. `membershipComputableInPolyTime` composes conversion and Boolean
  membership; `preservingMembershipComputableInPolyTime` also retains the
  original tagged query/dictionary pair, with copying charged to the input.
  `DictionaryConstruction.insert_eq_membership` specifies its branch selection.
  `DictionaryInsert.selectComputableInPolyTime` now consumes the nested tagged
  Boolean and original pair, returning the dictionary on true and cons on
  false. Exact loading, branch execution, cleanup and halt are checked;
  selection is bounded by `13n + 24` in its complete input length.
  `DictionaryInsert.computableInPolyTime` composes this with retained-input
  membership to compute conditional insertion, charging all phases in the
  original tagged query/dictionary size. Existing dictionary occurrences are
  preserved. `FrameMove.routine_exits` now moves one intact frame in exactly
  `4b + 4` steps, preserving unread-input and output suffixes.
  `FrameReverse.natural_body_exits` reverses an isolated frame body without
  reversing payload bits or removing occurrences, in exactly `2B + 3m + 1`
  steps for body bits `B` and frame count `m`. `outputsInTime` includes empty
  workspace, reset and halt with bound `5B + 1`; output body length is unchanged.
  `DictionaryConstruction.extend_eq_foldl_reverse` supplies the independent
  tail-first order contract. `FramedListReverse.prepare_exits` now separates
  the complete count header and reverses the body while preserving an arbitrary
  seed, in exactly `6H + 2B + 3m + 5` steps for header/body lengths `H`/`B`
  and entry count `m`, bounded by `6n + 5` in full source length `n = H + B`.
  `routine_exits` reattaches the unchanged header; `computableInPolyTime`
  packages full framed-list reversal with `10X + 7`, including workspace
  cleanup, reset and halt. `output_length` proves unchanged encoded size.
  `DictionaryInsertInput.natural_head_exits` now serializes one intact frame
  and the current dictionary as the insertion machine's tagged input in exactly
  `6q + 4d + 6` steps, retaining unread frames and the original count header.
  Its `prepare_exits` places the reversed body on the adapter's input stack
  within `10n + 7` steps while preserving the seed; `prepare_head_exits`
  connects preparation and the first tail-first query with exact summed cost.
  `DictionaryInsertCall.checked_exits` now loads that tagged word through
  the full insertion machine's input alphabet, invokes its complete program,
  and returns the framed result to the dictionary stack while retaining the
  unread stream and original header. Loading/return cost exactly `4N + 2`
  and `4M + 2` for input/output lengths `N`/`M`; `output_length_le` gives
  `M ≤ N + 2`, so the complete call costs at most `P(N) + 8N + 12`, with
  `P` the checked insertion polynomial. All private stacks and scratch clear.
  `DictionaryInsertStep.checked_exits` now lifts frame extraction/serialization
  into the caller side and composes it with that complete call, bounded by
  `P(N) + 14N + 18` in combined framed query/dictionary length. Its
  `prepare_head_exits` starts from the full source and processes its last
  occurrence first, retaining the original header and every remaining reversed
  frame. `Routines.extendRight_exits` preserves arbitrary private stacks and
  scratch at unchanged exact cost for both caller routines.
  `DictionaryFold.checked_exits` now loops over the full reversed body,
  preserving the original header and computing `DictionaryConstruction.extend`;
  `dedup_exits` gives exactly `List.dedup` from an encoded empty seed.
  Its evolving-accumulator cost recurrence charges every insertion and loop
  test. `budget_insert_le` reserves two count-header growth bits per remaining
  entry, bounding preparation plus folding by `n * (Q(3n) + 1) + 10n + 8`
  for full source-plus-seed bits `n` and one-step polynomial `Q`.
  `DictionaryBuild.computableInPolyTime` now packages standalone construction
  from a full framed source, initializing the encoded empty seed, running the
  checked fold and draining the retained header. Its bound `F(n + 1) + 2n + 2`
  includes canonical cleanup/reset/halt in original source bits `n`, where `F`
  is the seeded-fold polynomial. `DictionaryExtend.load_exits` now loads
  arbitrary tagged source/seed words in exactly `3n + 3` steps, reusing the
  empty count/header stacks as reverse buffers. `computableInPolyTime`
  packages general seeded construction with `F(n) + 5n + 4` in the original
  tagged input length, including header cleanup, empty workspace, reset and
  halt. Arbitrary seed repetitions survive. `LiteralVariable.literal_exits`
  now consumes one packed literal and emits exactly its framed variable,
  preserving arbitrary unread-input/output suffixes and clearing workspace.
  `FrameMove.payload_exits` reuses counted-payload framing in `3b + 3` steps;
  the complete adapter takes `b + 3(b - 1) + 5` steps (natural subtraction),
  bounded by `2L + 3` in complete literal-frame bits. Positive zero's empty
  payload does not consume the next frame. `output_length_le` proves no size
  growth; `computableInPolyTime` packages variable extraction under the exact
  standalone CNF literal frame, including reset and halt.
  `LiteralBody.literal_body_exits` now traverses an isolated literal-body
  stream, emits one framed variable per occurrence in reverse source order,
  retains an arbitrary output suffix and clears workspace. `runSteps_eq_sum`
  counts every extraction and loop test; `outputsInTime` includes reset and
  halt within `6B + 1` steps in original body bits `B`. Output size cannot
  grow. The exhaustion loop must not see count headers or trailing input.
  `OrderedLiteralBody.literal_body_exits` now restores source order on the
  same four stacks, returning the extracted body to input and then reversing
  complete frames. Exact cost is extraction plus `6V + 3m + 3` for output
  bits `V` and literal count `m`; `outputsInTime` includes empty workspace,
  reset and halt within `15B + 4` steps in original input bits `B`. Output
  size cannot grow, and repetitions survive. The ordered routine requires
  an isolated body and initially empty output. `CountedLiteralBody` now consumes
  exactly a preloaded unary count of literal frames while preserving arbitrary
  unread input and output suffixes. Its exact cost adds one count pop per
  occurrence to isolated extraction, bounded by `7B + 1` in consumed body bits;
  variables are emitted in reverse occurrence order, with no size growth.
  `CountHeader.natural_exits` now loads a framed binary header into that unary
  counter on the same Boolean layout, preserving both suffixes and clearing
  scratch within `b * (5n + 8) + 3` steps. `CountedClause.clause_exits` composes
  loading and traversal for one complete encoded clause; `clause_exitsLE`
  bounds the run by `N * (5N + 15) + 4` in original clause bits `N`, using
  `count_le_body_length` to bound the numeric count. The output retains all
  occurrences in reverse order without growth, and both suffixes survive.
  `OrderedClause.clause_exits` now extracts into an isolated buffer and embeds
  the checked frame reversal on that buffer/output layout, restoring source
  order while retaining both caller suffixes and clearing all workspace.
  `reverse_run` preserves exact reversal cost; `runBound_eq` charges `2V + 3m + 1`
  extra steps in variable-body bits `V` and occurrence count `m`.
  `clause_exitsLE` bounds the complete run by `N * (5N + 20) + 5` in original
  clause bits; `output_length_le` proves no growth separately.
  `CountedFormula.traversal_exits` now consumes a preloaded outer clause count
  independently of each clause's literal count, preserving both caller suffixes.
  It emits the global reverse of `Formula.vars`, including all repetitions
  across clauses, and clears all counts and scratch. Empty clauses consume an
  outer mark but emit no variable frames. `count_le_body_length` bounds the outer
  count even for empty clauses, and `traversalBound_le` gives `B * (5B + 21) + 1`
  in clause-body bits. `moveCount_exits` isolates the decoded outer count in
  exactly `2m + 1` steps. `formula_exitsLE` includes binary count loading, this
  transfer and all traversal within `N * (10N + 31) + 5` in original full formula
  bits, with no output size growth (`formula_output_length_le`).
  `OrderedFormula.formula_exits` now extracts that global reverse body into
  an isolated buffer and restores complete frames once into a seventh stack,
  emitting the source-order body of `Formula.vars` while retaining both caller
  suffixes and emptying all workspace. `restore_exits` preserves arbitrary
  unread input and both independent counters with unchanged exact cost.
  `runBound_eq` charges `2V + 3m + 1` restoration steps in variable-body bits
  and occurrence count; `formula_exitsLE` gives `N * (10N + 36) + 6` in full
  formula bits. `output_length_le` proves no growth separately, and
  `vars_length_le` reuses the existing occurrence bound in original input bits.
  `UnaryCount.routine_exits` now converts an isolated mark stack to its
  framed binary length above arbitrary caller output, clearing workspace.
  `increment_exits`, `countLoop_exits` and `emit_exits` account for successor,
  every mark/test and all transfers. `runSteps_le` and `outputsInTime` bound
  initialization, counting, emission, reset and halt by `m * (12m + 30) + 8`
  in supplied marks; `header_length_le` bounds the output by `2m + 1` bits.
  `computableInPolyTime` packages raw Boolean-list length under framed natural
  output. `MarkedFormula.moveFrame_exits` now charges one mark push per
  complete variable frame; `restore_exits` reverses only the isolated buffer,
  preserving caller input, both count stacks, output and previous marks.
  `formula_exits` emits the source-order body together with exactly
  `List.replicate formula.vars.length true` on an independent stack.
  Restoration costs `2V + 4m + 1`; `formula_exitsLE` gives
  `N * (10N + 37) + 6` in original formula bits. `output_lengths_le`
  bounds the body and marks separately. `FormulaVariables.header_exits` now
  embeds `UnaryCount.routine` in the emptied workspace, retaining caller input
  and the unused outer counter with unchanged exact cost. `formula_exits`
  prepends the total header, yielding the full `BinaryNatLists.encodeNatList
  formula.vars` above caller output with both suffixes preserved and workspace
  empty. `runBound_le` / `formula_exitsLE` give `N * (22N + 67) + 14` in original
  formula bits; `output_length_le` bounds the complete list by `3N + 1` bits.
  `outputsInTime` includes reset and halt; `computableInPolyTime` packages
  `Formula.vars` from binary CNF to `FramedNatList.finEncoding`.
  `FormulaDictionary.computableInPolyTime` now composes this conversion with
  `DictionaryBuild`, using `DictionaryConstruction.build_vars` to obtain
  exactly `Formula.variableDictionary`. `preservingComputableInPolyTime`
  returns that dictionary alongside the unchanged original formula, charging
  all copying and intermediate transfers through the checked composition and
  retained-input adapters. `prepare_encode_length_le` independently bounds
  the tagged output by `4N + 1` symbols in original formula bits; `lookup_prepare`
  identifies dictionary lookup with `denseIndex`.
  `LiteralDictionary.computableInPolyTime` now connects packed-literal variable
  extraction with tagged dictionary lookup, returning the unary first index
  or dictionary-length sentinel. `preservingComputableInPolyTime` retains
  the exact source literal, including polarity, and all dictionary entries;
  `withContextComputableInPolyTime` additionally retains independently encoded
  caller data. All copying, conversion and pair transfers are charged in the
  full original tagged input length; separate output-size bounds give `2N`.
  `retained_rename` gives semantic sign-preserving reconstruction, while
  `lookup_denseIndex` and `lookup_lt_dictionary_length` connect to the formula
  dictionary. `LiteralRename.assembleComputableInPolyTime` now emits the full
  unary literal in exactly one step per retained input symbol plus one step
  for exhaustion, sign emission and halt. `LiteralRename.computableInPolyTime`
  composes assembly with preserving lookup. `rename_dense` identifies its
  result for the formula dictionary, and `encode_length_le` bounds its output
  by the original tagged input length.
  `LiteralRenameStep.literal_exits` now consumes one packed frame from the
  raw stream, preserves the dictionary and arbitrary unread suffix, and
  appends the renamed literal to the logical output prefix. The prefix is
  stored in reverse for left-to-right traversal. For a frame and dictionary
  totaling `N` bits, loading, lookup and return together cost at most the
  renamer's polynomial at `N` plus `8N + 7`. `clause_head_exits` gives the
  occurrence-prefix invariant on a formula dictionary.
  `ClauseRename.dense_clause_exits` now consumes the counted body and appends
  its dense-renamed unary clause, including exactly one terminator. The loop
  retains the framed dictionary and unread suffix. With `N` body and dictionary
  bits together, its bound is `N * (Q(N) + 2) + 2` for the literal-step
  polynomial `Q`. The empty clause costs exactly two steps.
  `FramedClauseRename.dense_clause_exits` now starts at the binary header.
  The decoder writes directly to the loop's counter and retains the dictionary
  and unread stream. In full clause and dictionary bits `N`, header and body
  together cost at most `N * (5N + 8) + 3 + C(N)` for the counted-body
  polynomial `C`. A complete empty clause takes exactly five steps.
  `ClauseListRename.dense_clauses_exits` now traverses the framed clauses
  with an independent, preloaded outer count. It retains the dictionary and
  unread input and appends the unary encoding of `formula.denseRename` to
  the reverse-stored prefix. For body and dictionary bit length `N`, it
  costs at most `N * (P(N) + 2) + 1` with framed-clause polynomial `P`.
  `FramedFormulaRename.dense_formula_exits` reads the canonical outer
  count directly into the traversal's counter and renames the full binary
  formula. With complete formula and dictionary bit length `N`, header
  decoding adds at most `N * (5N + 8) + 3` steps to the traversal bound.
  For the formula dictionary, `N ≤ 4B + 1` in the original formula bits `B`.
  `OrderedFormulaRename.dense_formula_exits` emits the complete unary word
  in source order before a caller output suffix. Restoration empties the
  buffer in exactly `2L + 1` steps for `L` output symbols, adding at most
  `2B(B + 1) + 1` steps in original formula bits.
  `TaggedFormulaRename.prepared_load_exits` loads the tagged dictionary and
  formula onto those stacks in source order in exactly `3N + 3` steps for
  `N` tagged bits. Its `dense_formula_exits` composes loading with traversal,
  adding at most `12B + 6` steps. `DenseFormulaRename.outputsInTime` charges
  dictionary cleanup and gives canonical halt on any encoded pair.
  `DenseFormulaRename.computableInPolyTime` composes this with preparation
  to compute dense unary CNF from one binary formula. Its `satReduction`
  and `exactKReduction` give binary-to-unary polynomial many-one reductions
  for CNF-SAT and every fixed width, with `exactThreeReduction` at width three.
  The `BinaryConvert` reductions supply the reverse direction.
  `BinaryNatLists.decodeCanonicalNatPrefix_eq_some_iff` now characterizes
  strict decoding of one natural frame on arbitrary bits, including the exact
  unread suffix. `decodeCanonicalNatListPrefix_eq_some_iff` extends this to
  a length-prefixed list of naturals, checking the declared count before
  entering the body. `decodeCanonicalListsPrefix_eq_some_iff` applies the
  same count check to a nested list of clauses. At the whole-formula boundary,
  `CNF.Formula.decodeCanonical_eq_some_iff` characterizes exactly the binary
  words emitted by the CNF encoder. `CanonicalNatFrame.raw_exits` gives a
  finite TM2 verdict for one frame on arbitrary input. It checks the final
  payload bit, distinguishes zero from truncation and clears its mark stack
  in at most `2N + 2` steps for `N` input bits.
  `CanonicalCountHeader.raw_exits` also retains valid count digits most
  significant first and clears rejected digits in at most `3N + 5` steps.
  `CountFits.raw_exits` now also checks that the count is at most the
  remaining body length. A binary countdown takes one saturated predecessor
  per body bit, restores the entire body and retains the original digits
  only on success. Its bound is `N * (6N + 22) + 16` in complete raw input
  bits. `CountedNatEntries.fromDigits_exits` converts the accepted digits
  to marks and checks one canonical natural frame per mark. The first bad
  frame clears the remaining marks. `CanonicalNatList.raw_exits` combines
  both stages within `N * (11N + 37) + 22` steps and leaves the unread suffix
  in place. `CanonicalRowBody.raw_exits` checks the body of a nested
  clause list with preloaded row marks on a separate stack. Its first
  rejected row supplies the final unread suffix. `CanonicalCNF.prefix_exits`
  now loads those row marks from the checked outer header. `raw_exits`
  tests for suffix exhaustion in one further step, and `accepts_iff`
  characterizes the accepted words as exactly the formula encodings.
  `CanonicalCNF.inspect_suffix` bounds the unread bits even on rejection.
  After draining them, `computableInPolyTime` computes the singleton
  Boolean verdict within `N * (N * (11N + 48) + 55) + 26` steps, and
  `language_inP` proves polynomial-time decidability of well-formedness.
  `MachineAdapters.RawCNF.computableInPolyTime` now converts every raw word
  into a typed binary CNF formula. The machine preserves the original
  encoding on success and emits the encoding of `[[]]` on rejection.
  `RawCNF.satToTyped` and `satToRaw` now give both polynomial reductions
  for SAT. `exactKToTyped` and `exactKToRaw` do the same at each fixed width.
  Typed-to-raw encoding takes one TM2 step on the existing formula bits.
  `rawSAT_NPComplete` and `rawExactThreeSAT_NPComplete` transfer the typed
  results to languages on all bit strings. `RawCNF.satToExactThree` now
  reduces between the two raw languages directly. It normalizes the word,
  renames variables densely, splits each clause and emits canonical binary
  exact 3-CNF. Its finite TM2 bound is evaluated at the original bit length.
  `RawCNF.toExactThree_length_le` gives a direct output-size bound of order
  `N log N` for `N` original bits. It charges the exact clause count and the
  binary digit lengths of dense and fresh variable indices.
  `RawCNF.exists_replicate_empty_toExactThree_length_ge` matches that
  order for every input budget `N ≥ 13`. Repeated empty clauses fit in
  the budget and force at least `N · (2 · bits(N) + 1)` output bits.
  `RawCNF.exists_replicate_empty_toExactThree_steps_ge` charges the
  excess bits to actual TM2 steps using each machine's per-step push
  bound. `exists_replicate_empty_toExactThree_steps_gt_affine` gives a
  canonical counterexample to every affine time bound for the word map.
  `RawCNF.exists_replicate_positiveUnit_toExactThree_steps_ge` now gives
  the same step bound and budget threshold on satisfiable inputs. A single
  assignment satisfies every repeated positive unit clause, while the
  increasing fresh indices force the emitted frames to grow.
  `RawCNF.exists_singleton_replicate_positive_toExactThree_steps_ge` attains
  the same bound with one clause and one source variable for every `N ≥ 7`.
  The suffix of a single chain already contributes two growing fresh frames
  per literal occurrence.
  For a single clause listing positive variables `0, …, n−1` in order,
  `RawCNF.toExactThree_positiveRange_length_le` now bounds output bits by
  25 times input bits at every positive width. For arbitrary distinct
  names and signs, `RawCNF.toExactThree_distinct_length_le` proves the
  same factor. The factor is 35 when width zero is included. The exact
  output length differs from the positive range only by two bits for a
  negative first literal. For one clause with at most two occurrences
  per name, `Formula.encode_positivePairedRange_length_le_singleton`
  gives the exact minimum input size at fixed width. The positive clause
  on names `0, 0, 1, 1, …`, truncated to that width, attains it.
  `Chain.freshPairSize_sum_le_of_count_le_two` bounds the fresh link frames
  by `2P + 16n` bits for width `n` and original packed literal payload `P`.
  `Chain.doubledDenseFrameSum_le_of_count_le_two` bounds the doubled
  source frames after dictionary renaming by `P + 6n` bits. Together with
  the five-bit link headers, this gives `3P + 27n` bits for the link rows.
  `Chain.encode_chainThree_singleton_length` separates these links from
  the outer count and five fixed rows. Their combined cost is at most
  `10 * natWireSize n + 135`. `RawCNF.toExactThree_count_le_two_length_le`
  bounds the whole raw output by 25 times the original input for positive
  width. `toExactThree_count_le_two_length_le_all` gives 35 at all widths.
  On the paired positive range, `Formula.denseRename_positivePairedRange_unary_length`
  gives exactly `m(m+1)+1` symbols at width `2m` and `(m+1)²+1` at width
  `2m+1`. For `N` original binary bits and `U` intermediate symbols,
  `denseRename_positivePairedRange_unary_length_lower` proves
  `(N−3)² ≤ 4U · natWireSize(N)²`.
  `DenseFormulaRename.positivePairedRange_steps_lower_of_input_length`
  now gives `(N−3)² ≤ 4 T K · natWireSize(N)²` for every finite TM2
  emitting this intermediate in `T` steps with per-step push bound `K`.
  `DenseFormulaRename.positivePairedRange_steps_gt_affine_of_width` gives
  `T > aN + b` at every paired width `n ≥ 2 · 4^(6aK + bK + 2)`.
  `Formula.positivePairedRange_unary_length_gt_affine_of_width` proves
  the output-size threshold for both parities. The earlier even-width
  existence results follow by taking the threshold itself.
  `Formula.encode_positivePairedRange_succ_length` separates the new literal
  frame from the change in the width header. The total increase is at most
  `natWireSize n + 2` bits. For each budget `B ≥ 4`,
  `Formula.exists_positivePairedRange_length_in_budget` gives an input
  using `N ≤ B < 2N` bits. Once the width threshold for slope `2a` fits,
  `DenseFormulaRename.exists_positivePairedRange_steps_gt_affine_in_budget`
  gives such an input with actual halting time `T > aB+b` for every budget
  from that point onward. For every `B ≥ 4`,
  `DenseFormulaRename.exists_positivePairedRange_steps_lower_in_budget`
  gives a single paired input forcing `(B−6)² ≤ 16 T K · natWireSize(B)²`
  for all dense-renaming machines. For the greatest width `n` that fits,
  `Formula.positivePairedRange_budget_lt_mul_natWireSize` gives
  `B < (n+1) · natWireSize(B)`. Together with `(n+1)² ≤ 4U`, this yields
  `B² ≤ 4U · natWireSize(B)²` for unary output size and
  `B² ≤ 4 T K · natWireSize(B)²` for actual steps
  (`DenseFormulaRename.exists_positivePairedRange_steps_lower_in_budget_unshifted`).
  For the specific sequential raw SAT-to-exact-three machine,
  `RawCNF.toExactThree_steps` counts the five component runs and the
  four transfers. The transfer from dense renaming to chain splitting
  costs exactly `4U + 4` steps. For each `B ≥ 4`,
  `RawCNF.exists_positivePairedRange_toExactThree_steps_lower_in_budget`
  gives a paired input of length `N ≤ B < 2N` with
  `B² ≤ T · natWireSize(B)²` for this machine's actual steps `T`.
  `Chain.unary_chainThree_singleton_length` now gives the splitter's
  unary output length `V = 2n² + 26n + 2U + 67` for any single clause
  of width `n` and unary input length `U`. On the paired range,
  `V ≥ 10U + 22n + 57`. Charging both unary transfers gives
  `11 B² ≤ T · natWireSize(B)²` for each `B ≥ 4` on a fitting paired
  input (`RawCNF.exists_positivePairedRange_toExactThree_steps_lower_in_budget_both_transfers`).
  Next identify the splitter's actual TM2 steps with `ChainMachine.cost`
  and bound the interpreter time from below in terms of the symbols it emits.
- Connect `phd-thesis-lean`'s concrete regression compiler to the common
  encoded exact-3-SAT language.
- Re-express its construction bound in the shared bit-level computational
  model.
- Compose it with exact 3-SAT hardness.
- Add further NP-hardness reductions without coupling them to thesis-specific
  mathematics. Done for Max-Cut: `MaxCutMachine.encodedMaxCut_NPHard`, which the
  thesis's Max-Cut based results (`thm:fixed-prime-hardness`, `thm:main`,
  `thm:nested-easy-hard-easy`) can use for their NP-hardness transfer.

## Milestone 6: Palomar registration

Long-term publication target: register one or more research-level results from
this repository in [Palomar](https://palomar-registry.org/) once the relevant
foundations and headline theorems are mature. Palomar records an individual
result at an immutable public-repository commit rather than registering a
repository as a whole.

- Select a self-contained headline theorem with a concise informal account.
- Expose the statement in a small, readable `Challenge.lean` module and the
  proved declaration in a matching `Solution.lean` module.
- Add the Comparator configuration, `formalization.yaml`, and a root licence,
  with accurate provenance, automation, review, and limitation disclosures.
- Pass the full build, unfinished-proof scan, axiom audit, and Palomar's
  Comparator checks.
- Commit and push the exact public snapshot before submission.

This milestone records a future target; it does not claim that the repository
has been submitted to or registered by Palomar.

## Non-goals for the initial foundation

- Reproducing every theorem in the Coq Undecidability Library.
- Defining a second p-adic mathematics library.
- Treating raw source-code operation counts as polynomial Turing time.
- Calling a conditional hardness theorem an end-to-end NP-hardness proof.
