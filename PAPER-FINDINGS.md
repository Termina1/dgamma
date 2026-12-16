# Two counterexamples to Theorem 73

For the authors of *A Programming Paradigm for Spatiotemporal Composability*. Line numbers refer to the extracted paper text (`cordis-paper.txt`); declaration names refer to the Idris 2
mechanization. The two counterexamples are independent: one defeats the required placement of inputs, the other defeats exact effect equality even when both traces are already canonical.

## 73(1): root-first canonical form need not exist (`bb6b86753`)

**Printed claim (2298–2305).** The common premises are a quiescent final state with no failed fiber, pairwise independent steps (Def. 60), and components total on their provisions (Def. 69);
`A` is the support of Def. 67. Part (1) says:

> γT is reached, up to the names whose entries the reduction withdraws,
> from γ0 by a sequence that takes the same orchestration steps in their original order,
> those at a fiber the orchestrator inserted preceding every lifecycle step and each of the rest
> following the step that registered the fiber it acts on, and that takes, for an enumeration
> n₁, …, nₖ of A linearizing ⊲, one episode of each nᵢ in that order.

**Scenario.** From an empty registry, insert a root registrar. In its sole iteration (L-Finish) it registers a child C declaring provision key `k`. C cannot activate: it requires a different,
unavailable key. Retire and remove C, then insert root P, which declares the same `k`, and retire P without removing it. All three raw names are distinct. The registrar stays active, with the
sole open episode; no birth is eligible for withdrawal. A retired but resident P still reserves `k`: O-Insert checks declared provisions of all resident entries, not installed tables or
retirement bits (1281–1297).

**Typed instance.** In `research/DGamma/CP5L3R69PaperEndpointRefuted.idr`:

- `DGamma.CP5L3R69PaperEndpointRefuted.checkedOpenEvents` checks the trace from the empty registry with the registration inside L-Finish, not as a separate input; `.checkedOpenOrchestration`
  gives the exact input word. `.openAllCuts` checks well-formedness and absence of failure throughout, and final quiescence. `.openBirthsUnique` includes the internal birth.
- `DGamma.CP5L3R69PaperEndpointRefuted.openDef60` checks both clauses of (55) for distinct fibers, including the two instances of the inert plugin. `.catalogProvisionTotal` covers all inputs
  to the terminal iteration: the registrar declares nothing, and the plugin always raises if run, so a successful finish cannot omit a key. The trace never runs that iteration.
  `.openRegistrationYields` and `.openRegistrationRecovery` check the concrete Def. 47 yield and its inverse on the exact effect projection; the inverse is not run in the trace.
- `DGamma.CP5L3R69PaperEndpointRefuted.openSupportOrder` gives support `[0]` and its linearization; `.openPrecedenceAcyclic`, `.checkedOpenEpisodes`, and `.openWithdrawsNothing` check
  acyclicity, the sole episode, and no licensed withdrawal. `.Paper73CanonicalResult` packages the printed placement and endpoint obligations. `.paperThm73Part1Refuted` rejects **every** such
  result, even allowing Lemma 56 bijections fixing the external names.

**Why the proof fails, in two distinct places.**

1. **Literal Lemma 71(2) (2235–2242, 2253–2261).** On a separate trace, L-Finish at 0 registers 1, then O-Insert at 2 names 1 as its parent. The actors differ and the activation does not
   register 2. But the earlier cut lacks the parent. The proof treats the premises of the insert as either local to 2 or relaxed by reducing the registry; parent presence is neither (1281).
   `DGamma.CP5L3R69PaperEndpointRefuted.adjacentParentGuardHypotheses`, `.adjacentFinishEdge`, `.adjacentInsertExists`, and `.literalLemma71Part2Refuted` give the premises, the original
   adjacent pair, and impossibility of the moved insert. A local repair must check the parent at the earlier cut and keep the freshness and declared-key guards true in the swapped replay.
   Restricting this case to root inserts removes the parent obstruction only; it narrows the lemma.
2. **Root hoisting itself (2322–2331).** In the main trace, registration must precede C's controls, which by original orchestration order precede P's insert. Root-first puts that insert
   *before* registration, a cycle. The only activation/input neighbor acts on the very child just registered, so Lemma 71(2) cannot start the hoist. The late insert would first have to cross
   C's O-Remove, a second orchestration step: this both reverses input order and fails the key guard while C is still resident. Even dropping C's controls would not help: root-first leaves P
   resident when the registrar tries to register C, whatever name it draws. See `DGamma.CP5L3R69PaperEndpointRefuted.openNotAdjacent71`, `.lateRootCrossingRemovalBlocked`, and
   `.paperRootFrontRegistrationBlocked`. The witness uses no externally inserted non-root fiber.

**Repair and cost.** Keep input order and registration scope, but replace unconditional root priority by guard-preserving placement: in particular, keep the removal that frees a declared key
before any conflicting birth (including births inside iterations). Later inputs may inherit that barrier. `DGamma.CP5L3R69PaperEndpointRefuted.checkedOpenCommandScope` and
`.repairedOpenReaches` show that this witness can retain its original tape and exact endpoint; they do not prove a general normalizer. This option admits late inputs and changes the
block-sorting argument. To retain root-first, restrict the theorem to traces with admissible hoists (in particular, no required child-control/release-before-root ordering); this excludes legal
service replacement traces. Changing O-Insert to ignore retired declarations would instead change the single-source rule. Part (2) is vacuous **on this witness** if “such sequences” means
canonical sequences.

## 73(2): independence does not give exact confluence (`3b69d94d8`)

**Printed claim (2298–2300, 2306–2307).** Under the same common premises:

> Any two such sequences from γ0 taking the same orchestration steps reach
> states related, after a renaming as in Lemma 56, by ≃ and by ≈.

**Scenario.** Starting at ambient value 0 with an empty registry, both traces insert the same two roots in the same order. Both components have no dependencies or provisions. A's sole
iteration swaps ambient values 0 and 1; B's swaps 1 and 2. Each is its own exact inverse and has no continuation. Run the two full episodes in order A then B or B then A. Both orders are
canonical (the two supported roots are incomparable); neither closes or fails. The endpoints have identical registries and empty tables, but ambient values **2** and **1**, respectively. Eq.
(53) sees the same coeffects and controls; Def. 53's `≈` sees the ambient difference (1662–1673). Lemma 56 can rename fibers, not ambient values (1763–1775).

**Typed instance.** The following modules are in `research/DGamma/`:

- `DGamma.CP5ConfluencePaperCounterexample.traceAB`, `.traceBA`, and `.counterSameRegistry` give the checked tapes and equal final registries.
  `DGamma.CP5ConfluencePaperCounterexampleInputs.counterSameInputs` supplies the actual `SameOrchestrationModuloGenerated` witness; `.counterUniqueAB`, `.counterUniqueBA`, and
  `.counterProvisionsTotal` supply raw-name uniqueness and Def. 69 (empty provisions).
- `DGamma.CP5ConfluencePaperCounterexampleRefutation.printedAB` and `.printedBA` package the empty start, all-cut well-formedness and failure-freedom, acyclicity, quiescence, provision
  totality, raw uniqueness, canonical episode order and the actual effects of the trace. `DGamma.CP5ConfluencePaperCounterexampleLaws.paperIndependence` checks both clauses of Def. 60 for the
  full generated monoids, with stable yields in both directions. `.swapEStar` and `.paperSwapLiftRecovers` check the Defs. 36/37/51 witnesses and exact recovery of the state and previous
  accumulator (Thm. 15, 532ff.).
- `DGamma.CP5ConfluencePaperCounterexampleNative.nativeAB` and `.nativeBA` identify the paper forward, inverse and termination with the actual native L-Finish stages; `.counterConfined` checks
  Def. 48 (1336ff.). `DGamma.CP5ConfluencePaperCounterexampleLaws.counterSimeq` witnesses `≃` under identity, while `DGamma.CP5ConfluencePaperCounterexampleNative.counterNotApprox` rules out
  `≈` under every bijection. `DGamma.CP5ConfluencePaperCounterexampleRefutation.refutePrintedTheorem73Part2` consumes the printed conclusion with both relations and derives `Void`.

**Why the proof fails.** At the cut after both L-Begins, both finishes are enabled. Swapping them really is executable, but reaches the other ambient value
(`DGamma.CP5ConfluencePaperCounterexampleNative.refuteLemma71SameState`). Lemma 71(1) obtains commutation only up to `≃` from the first line of (55) (1877), then treats the composite as
unchanged (2250–2252). Separate control edits, confinement, and exact individual inverse laws do not turn observational commutation into `≈` commutation. If “same” in Lemma 71(1) is read under
the paper's `≃` convention (1612–1615), that half survives this example; the later use to preserve both observations at 2361–2363 does not. The stronger native `TraceIndependent` already
requires ambient-exact commutation and rejects these runs (`DGamma.CP5ConfluencePaperCounterexampleNative.counterNotTraceIndependent`).

**Repair and cost.** Require commutation also modulo `≈` (or exact commutation), with congruence and yield conditions sufficient for composition; this preserves the intended exact conclusion
at the cost of excluding effects allowed by Def. 60 today. Alternatively, restrict writes to owned keys and ensure the observations determine the full compared effect state on eligible cuts
(in particular, no hidden ambient writes); confinement alone is too weak. Or keep Def. 60 and ask only for `≃` in Part (2), giving up equality of ambient state and exact tables. That removes
this obstruction, not the independent placement problem or the need to revisit other exactness arguments.

## Earlier mechanization findings relevant to the definitions

- **A8 — declaration occupancy is not installedness.** An earlier native probe with components that can actually install `k` showed that the root-first prefix leaves a retired but resident
  root whose declaration blocks the child (`DGamma.R174O17SortedProvisionGuard.r174SortedProvisionGuardChecks`; O-Insert, 1281–1297; Def. 69, 2214–2220). The complete open-episode witness
  above lifts the guard probe to a refutation of the printed Part (1), without any raw-name reuse.
- **A10 — specify which commands belong to an episode block.** A lifecycle-plus-child-insert grammar leaves a generated child's O-Retire/O-Remove outside the block; a root-placement rule alone
  does not eliminate gaps. The checked R191 trace has a child retirement between foreign blocks (`DGamma.R191CanonicalChildRetirementGap.r191ChildGapTrace`); it was a grammar probe, not a
  fully certified counterexample to canonical form. `DGamma.L2R1R191Relocation.r191RelocatedTrace` reorders that retirement next to its parent's block at the same endpoint. Lines 2328–2331
  need both a grammar admitting own-child controls and a legal relocation argument; admitting the commands is not itself a relocation proof.
- **A12 — extending the block grammar is not enough.** Even after the parent block contains its child's retire/remove, a forced root insert can occupy the gap before the next episode
  (`DGamma.L2R2SmallBlocks.smallExtendedBlocks`). The same tape has zero gap if the root is attached to the releasing block (`DGamma.L2R3SmallAttached.smallAttachedBlocks`). A later key-free
  root may still have to follow that forced root to preserve input order (`DGamma.L2R3BarrierOrder.rThenSCannotReverse`). A revised normal form can attach ordered bundles after their release
  or account for these gaps explicitly; these are checked examples, not a general sorting result.
- **A11 — distinguish current names from historical generations.** An endpoint bijection may swap names 1 and 2 once both are absent, even when the matched historical trace registered only 1.
  It cannot then transport that birth to a birth of 2 (`DGamma.R192RemovedBirthCurrentNameProbe.r192E8CurrentDoesNotGiveHistoricalBirth`). Separate correspondence of historical birth
  occurrences from renaming of resident entries (Defs. 47/53, 1315ff./1616ff.; Lemma 56, 1763–1777). This refutes a research bridge's inference, not the paper's confluence conclusion.
- **A block swap can require renaming.** Two adjacent blocks carry attached root insertions whose literal replay in the opposite order would force distinct names 6 and 2 to coincide
  (`DGamma.R214bPairClosed.r214bPairDeniesOperational`). The same pair has a checked reverse execution using the swap 6 ↔ 2 and keeping external inputs literal
  (`DGamma.R220BATrajectory.r220RenamedEndpoint`, `.r220LiteralSameInputs`, and `DGamma.R221BAInvariantFinal.r221BAReplayInvariantBundle`). This supports swapping up to Lemma 56, not
  unconditional literal replay. It does not repair noncommuting ambient effects.
- **CP3 — specify “same orchestration steps” for generated fibers.** The host candidate `DGamma.CP3.confluenceTheorem` is not the printed claim. Its `SameOrchestrationModuloGenerated` lets a
  supplied historical map pair child programs of lengths 2 and 1; the raw endpoint map can be identity (`DGamma.CP5L3R16ConfluenceCandidateRefuted.l3r16ConfluenceCandidateRefuted`). Choosing
  maps later still cannot match a child with descendants that has no compatible peer (`DGamma.CP5L3R29RejectChosenObligation.l3r29RejectChosenObligation`). Matching births alone also admits a
  one-sided O-Retire on a still-resident generated child (opposite final bits; `DGamma.CP5L3R33LengthCandidateRefuted.l3r33LengthCandidateRefuted` and
  `DGamma.CP5L3R35RejectFixedObligation.l3r35RejectFixedObligation`). Distinguish the effect-internal inverse's retirement from commanded child controls; match commanded births and
  Retire/Remove bilaterally by action kind and current generation (cf. 2354–2361). This strengthens the host premise; it is not a new paper refutation.

One separate scope point: if Part (2) is meant to compare **unreduced** original endpoints, two traces with the same root insert/retire inputs can differ by an optional closed episode that
leaves a retired key-reserving child on only one branch. No renaming supplies the missing registry entry, and a later O-Insert can distinguish the branches (Lemma 57(2), 1783–1789;
`DGamma.CP5L3R69PaperEndpointRefuted.paperEndpointRefuted` and `.paperFutureInputDistinguishes`). Comparing pruned endpoints avoids that witness, but is not a claim that vestigial entries are
invisible to every future input. It does not avoid the ambient counterexample above.
