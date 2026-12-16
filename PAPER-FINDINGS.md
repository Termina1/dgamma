# Theorem 73: two counterexamples and an endpoint clarification

For the authors of *A Programming Paradigm for Spatiotemporal Composability*. Lines refer to `cordis-paper.txt`, identifiers to the Idris 2 mechanization. The placement and exact-effect counterexamples are independent.

## 73(1): root-first canonical form need not exist (`bb6b86753`)

**Printed claim (2298–2305).** The common premises are a quiescent final state with no failed fiber, pairwise independent steps (Def. 60), and components total on their provisions (Def. 69); `A` is the support of Def. 67. Part (1) says:

> γT is reached, up to the names whose entries the reduction withdraws, from γ0 by a sequence that takes the same orchestration steps in their original order,
> those at a fiber the orchestrator inserted preceding every lifecycle step and each of the rest following the step that registered the fiber it acts on, and that takes, for an enumeration n₁, …, nₖ of A linearizing ⊲, one episode of each nᵢ in that order.

**Scenario.** From an empty registry, insert a root registrar. In its sole iteration (L-Finish) it registers a child C declaring provision key `k`. C cannot activate: it requires a different,
unavailable key. Retire and remove C, then insert root P, which declares the same `k`, and retire P without removing it. All three raw names are distinct. The registrar stays active, with the
sole open episode; no birth is eligible for withdrawal. A retired but resident P still reserves `k`: O-Insert checks declared provisions of all resident entries, not installed tables or
retirement bits (1281–1297).

**Typed instance (`DGamma.CP5L3R69PaperEndpointRefuted`).** `.checkedOpenEvents` checks the empty-origin trace with registration inside L-Finish; `.checkedOpenOrchestration` gives the input word.
`.openAllCuts` checks well-formedness, failure-freedom and final quiescence. `.openBirthsUnique` includes the internal birth. `.openDef60` checks both clauses of (55), including the plugin pair.
`.catalogProvisionTotal` covers all terminal-iteration inputs: the registrar declares nothing, and the plugin always raises if run. `.openRegistrationYields` and `.openRegistrationRecovery`
check the Def. 47 yield and its inverse on the exact projection. `.openSupportOrder` gives support `[0]`; `.openPrecedenceAcyclic`, `.checkedOpenEpisodes`, and `.openWithdrawsNothing` check
acyclicity, the sole episode and no licensed withdrawal. `.paperThm73Part1Refuted` rejects **every** `.Paper73CanonicalResult`, even with a Lemma 56 bijection fixing external names.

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
service replacement traces. Changing O-Insert to ignore retired declarations would instead change the single-source rule. Part (2) is vacuous **on this witness** if “such sequences” means canonical sequences.

## 73(2): independence does not give exact confluence (`3b69d94d8`)

**Printed claim (2298–2300, 2306–2307).** Under the same common premises:

> Any two such sequences from γ0 taking the same orchestration steps reach states related, after a renaming as in Lemma 56, by ≃ and by ≈.

**Scenario.** Starting at ambient value 0 with an empty registry, both traces insert the same two roots in the same order. Both components have no dependencies or provisions. A's sole
iteration swaps ambient values 0 and 1; B's swaps 1 and 2. Each is its own exact inverse and has no continuation. Run the two full episodes in order A then B or B then A. Both orders are
canonical (the two supported roots are incomparable); neither closes or fails. The endpoints have identical registries and empty tables, but ambient values **2** and **1**, respectively. Eq.
(53) sees the same coeffects and controls; Def. 53's `≈` sees the ambient difference (1662–1673). Lemma 56 can rename fibers, not ambient values (1763–1775).

**Typed instance (`research/DGamma/`).**
- `DGamma.CP5ConfluencePaperCounterexample.traceAB`, `.traceBA`, and `.counterSameRegistry` give the checked tapes and equal final registries. `DGamma.CP5ConfluencePaperCounterexampleInputs`
  provides `.counterSameInputs` (`SameOrchestrationModuloGenerated`), `.counterUniqueAB`, `.counterUniqueBA`, and `.counterProvisionsTotal` (Def. 69, empty provisions).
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

**Repair and cost.** Require `≈` (or exact) commutation plus sufficient congruence and yield laws, excluding some effects Def. 60 currently allows. Alternatively, restrict writes to owned keys
and make the observations determine the full effect state on eligible cuts (no hidden ambient writes); confinement alone is too weak. Or keep Def. 60 and drop `≈` from Part (2), giving up
exact ambient and table equality. None of these options resolves the independent placement problem.

## 3. Clarify which original endpoint controls are compared (`repairedO21Refuted`)

If Part (2) is read as comparing the literal original endpoints with vestiges retained, original `≃` fails even under stronger native hypotheses: the checked closing forests have
`SameOrchestrationModuloGenerated`, A9 `GeneratedOrchestrationMatched`, native `TraceIndependent`, raw-name uniqueness, guard-preserving canonical schedules and exact canonical replay.
Their childful withdrawn middle entries force differently programmed external roots to correspond; every Lemma 56 bijection fails, even if individually vestigial leaves may be ignored
(`DGamma.CP5L3R70O21ExistentialRefuted.repairedO21Refuted`). The simpler key-reserving vestige can still block a later O-Insert
(`DGamma.CP5L3R69PaperEndpointRefuted.paperEndpointRefuted` and `.paperFutureInputDistinguishes`).

Part (1) already says “up to the names whose entries the reduction withdraws” (2302). If Part (2) is lifted to originals, state that qualification for **controls**: prune just those
withdrawn entries by Lemma 57 (1783–1793), checking retired, `Inactive(⊥)`, empty table and no child **at each deletion**. Do not erase a childful entry in one step or infer
invisibility to future inputs. Keep ambient state and tables exact on the originals (1664–1667). This is a necessary clarification, not a third bug unless the literal reading is intended.

## Earlier mechanization findings relevant to the definitions

- **A8 — occupancy is not installedness.** `DGamma.R174O17SortedProvisionGuard.r174SortedProvisionGuardChecks` is the earlier key-guard probe generalized by item 1 above.
- **A10/A12 — define episode extent.** R191 has a generated retirement between foreign blocks (`DGamma.R191CanonicalChildRetirementGap.r191ChildGapTrace`); a legal relocation is
  checked in `DGamma.L2R1R191Relocation.r191RelocatedTrace`. A forced root can still sit in the gap after the releasing block unless attached to it (`DGamma.L2R3SmallAttached.smallAttachedBlocks`);
  a later key-free root may inherit that barrier (`DGamma.L2R3BarrierOrder.rThenSCannotReverse`). The grammar and the guarded relocation argument are separate (2328–2331).
- **A11 — distinguish current names from historical generations.** An endpoint bijection may swap names 1 and 2 once both are absent, even when the matched historical trace registered only 1.
  It cannot then transport that birth to a birth of 2 (`DGamma.R192RemovedBirthCurrentNameProbe.r192E8CurrentDoesNotGiveHistoricalBirth`). Separate correspondence of historical birth
  occurrences from renaming of resident entries (Defs. 47/53, 1315ff./1616ff.; Lemma 56, 1763–1777). This refutes a research bridge's inference, not the paper's confluence conclusion.
- **A block swap can require renaming.** Two adjacent blocks carry attached root insertions whose literal replay in the opposite order would force distinct names 6 and 2 to coincide
  (`DGamma.R214bPairClosed.r214bPairDeniesOperational`). The same pair has a checked reverse execution using the swap 6 ↔ 2 and keeping external inputs literal
  (`DGamma.R220BATrajectory.r220RenamedEndpoint`, `.r220LiteralSameInputs`, and `DGamma.R221BAInvariantFinal.r221BAReplayInvariantBundle`). This supports swapping up to Lemma 56, not
  unconditional literal replay. It does not repair noncommuting ambient effects.
- **CP3 same-inputs refutations (host statements, not the printed claim).** `DGamma.CP5L3R16ConfluenceCandidateRefuted.l3r16ConfluenceCandidateRefuted` refutes `DGamma.CP3.confluenceTheorem`:
  the accepted historical map pairs child programs of lengths 2 and 1 although identity works at the endpoint. Choosing a map later is insufficient: a child with descendants has no compatible
  peer under any map (`DGamma.CP5L3R29RejectChosenObligation.l3r29RejectChosenObligation`). Birth matching alone admits a one-sided O-Retire of a still-resident child and opposite final retired
  bits (`DGamma.CP5L3R33LengthCandidateRefuted.l3r33LengthCandidateRefuted`, `DGamma.CP5L3R35RejectFixedObligation.l3r35RejectFixedObligation`).
- **A9 — match the targets of generated controls.** In `DGamma.CP5CanonicalLiteralNativeRefuted.literalNativeEndpointRefuted` (`52efee821`), a registrar draws 1 and 2 for a toggler and an identity component in opposite orders. Both runs retire 1, but that retires different current generations. The surviving children leave different ambient bits despite native independence.
  Strict A9 (`GeneratedOrchestrationMatched`) permits lifecycle reorderings but excludes the R214/R220 root-bearing swap and L2R50 sibling-release pair because they reverse matched generated controls. The paper arguably permits these reversals (2306–2307, 2354–2363). The order-free version keeps the pairing, not its chronology.

## What the mechanization proves

Both results in `DGamma.CP5Theorem73` concern two finite native traces. Neither assumes a canonical schedule, a successful search, or an endpoint equation.
- **Origin and registrations.** The traces start from the same state with a well-formed empty registry (Defs. 53, 58). `AlignedTransitions` uses the chosen name/key equalities. `RegistrationDiscipline` checks the ranked protocol for Def. 47 and Lemma 68; `UniqueRawNameInsertions` forbids raw-name reuse within each trace. Support (Def. 67) is derived.
- **Endpoints.** Both are quiet and failure-free (Thm. 73, 2298–2300), and `TraceComponentsTotal` requires provision totality (Def. 69).
- **Independence.** `TraceIndependent` is strictly stronger than Def. 60. The ambient counterexample above shows why commutation only up to `≃` cannot establish exact `≈`.
- **Same inputs.** `SameOrchestrationModuloGenerated` matches the ordered external commands and generated births. Order-free A9 (`GeneratedOrchestrationPaired`) additionally pairs generated Retire/Remove occurrences bijectively by kind and current generation under that same birth map, without fixing their relative order.

**Part (1), `theorem73CanonicalFormOrderFree` (`5cd47584d`).** Both traces share one least licensed, guard-checked native execution. Support rank and stable occurrence IDs guide selection; scope and key release can prevent root-first placement. The selected endpoint agrees with both sources as below. Determinism is relative to the interpreted common roster built from the shared inputs, not proved for independently rebuilt catalogues.

**Part (2), `theorem73ConfluenceOrderFree` (`4981bb975`).** One Lemma 56 map gives `≃` on the original registries after certified leaf-first Lemma 57 pruning of exactly the reduction’s withdrawals, and `≈` on the **original** ambient state and ordered owner tables. It does not assert literal control equality before pruning.

**Non-vacuity.** The licensed 18-edge R214/R220 traces exchange two root-bearing blocks and their generated controls while retaining all eight external commands. `DGamma.R220Part1NonVacuity.licensedPairCanonicalForm` and `DGamma.R220OrderFreeNonVacuity.licensedPairLeafPrunedConfluence` instantiate the respective native theorems with checked premises and extract their conclusions.
