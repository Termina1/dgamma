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

**Split-host note: a licensed registration must actually be taken.** The two executions in `DGamma.CP5Theorem73BareCounterexample.bareInputDerivationRefuted` share their sole root insert and tagged identity Finish. Only the longer trace takes the licensed child insert, and the parent never unloads, so this extra birth cannot be discarded or matched. The host checks a child insert's licence when the insert is taken; Definition 47 (1315–1319) instead takes the insertion as the iteration itself. This is a mechanization artifact, not a counterexample to the paper or to Lemma 56. H1 (`RegistrationsTaken`) restores that part of the derivation by requiring each tagged yield to be taken exactly once at its cursor. `rightRegistrationsTaken` and `leftRegistrationsNotTaken` separate the original two tapes. The full derivation also has to account for orchestration commands on generated names (2306–2307, 2354–2361).

**Matching generated commands requires the birth renaming.** `faithfulBareInputDerivationRefuted` checks the crossed draws with H1 on both tapes. Their sole generated command is literally `ORetire 1`, so H2 as raw-command word agreement holds under the identity even in strict order. But the registrar draws names 1 and 2 for the same two iterator positions in opposite orders. Matching those births exchanges the names, while matching the commands fixes 1. One tape activates the toggle child, the other the identity child, so their ambient states differ. No choice of generation bijection can provide both the registration match and order-free A9. This is a limitation of the raw-word hypothesis, not a counterexample to Lemma 56 or to Theorem 73 with generated commands compared under the renaming of corresponding births. The existing birth-aware A9 remains necessary for the native wrappers.

**Matching trees before comparing controls also fails.** In `DGamma.CP5Theorem73BareCounterexample.registrationTreesCorrespondRefuted`, both quiet, failure-free, native-independent runs faithfully take the same root’s tagged child birth. Only one retires that child before it can activate; in the other the child activates and faithfully registers a grandchild. Neither run unloads, so the surviving generated-birth counts are one and two, and every birth bijection fails. Yield stability fixes what an iteration registers **if it runs**, not which generated registrars activate. This example does not have a shared full orchestration word.

**Paper finding: even the whole chronological word under one raw-name bijection is insufficient.** `DGamma.CP5Theorem73FaithfulBareCounterexample.fullWordInputDerivationRefuted` checks the crossed draws under `SameOrchestrationWordUnder χ`, with χ the identity: the full word on both sides is `[OInsert 0 Root rootControl, ORetire 1]`. Both checked tapes start from the same well-formed empty state with ambient `False`, use aligned dictionaries and distinct raw births, satisfy `RegistrationsTaken` (both Def. 47 yields taken at their cursors), `RegistrationDiscipline`, `TraceComponentsTotal`, and native `TraceIndependent`, and end quiet and failure-free. Root 0 always registers the toggle child first and the identity child second, drawing `(1,2)` in one run and `(2,1)` in the other. The same retirement therefore suppresses different components. Only child 2 activates on each run; the first final bit is `False` and the second `True`. No renaming changes ambient, and no output bundle exists even if its maps may differ from χ.

This is not the split-host omission above. In the paper, each birth can be folded into its tagged iteration; neither tape unloads or reuses a name, and both are already in canonical episode order. Provisions are empty. For the printed Def. 60 laws, the registrar and its yielded retirements edit only registry controls, and the two child programs act only as a fixed toggle and identity on ambient; these maps commute across actors and leave one another’s yielded component, continuation and inverse unchanged. The typed refutation uses the native independence witness. On the literal full-word reading of Theorem 73(2) (2306–2307, 2354–2361), the printed hypothesis does not determine a registration-tree correspondence **compatible with the generated commands**: the trees alone correspond by swapping 1 and 2, but the word forces 1 to be fixed. The theorem needs birth correspondence and command agreement under the **same** map (or an equivalent hypothesis). This clarifies “the same orchestration steps”; it does not refute Lemma 56 equivariance or a reading that already requires that compatibility.

**Part (1), `theorem73CanonicalFormOrderFree` (`5cd47584d`).** Both traces share one least licensed, guard-checked native execution. Support rank and stable occurrence IDs guide selection; scope and key release can prevent root-first placement. The selected endpoint agrees with both sources as below.

**Determinism across independent rosters, `theorem73CanonicalFormOrderFreeDeterministic` (`002c93c3d`).** Under those same hypotheses, build the full roster with the left trace as reference, then build it again with the right trace as reference. The two calls to `theorem73CanonicalFormOrderFree` select the same native action word up to a single Lemma 56 map, including the names of later-removed children. Neither equal catalogues nor equal search results are premises. Protocol rank, the root's position in the external births, the parent-local registration path and the copy number within each class determine the stable IDs. Physical birth order and the order used to enumerate support need not coincide. Both constructions recover the same permitted tags from the two originals and the two Lemma 72 reductions, and the verifier accepts exactly the corresponding renamed words. This compares the two orientations of the given matched pair, not arbitrary replacements of that pair.

`DGamma.R220PaperDeterminismNonVacuity.licensedPairPaperWordDeterminism` (`c103189e3`) applies the theorem to R214/R220. `DGamma.R220IndependentRosters.pairIndependentSelectedNativeWords` (`2b5411dfa`) independently identifies both selected words with the same concrete 18-action execution.

**Part (2), `theorem73ConfluenceOrderFree` (`4981bb975`).** One Lemma 56 map gives `≃` on the original registries after certified leaf-first Lemma 57 pruning of exactly the reduction’s withdrawals, and `≈` on the **original** ambient state and ordered owner tables. It does not assert literal control equality before pruning.

**Non-vacuity.** The licensed 18-edge R214/R220 traces exchange two root-bearing blocks and their generated controls while retaining all eight external commands. `DGamma.R220Part1NonVacuity.licensedPairCanonicalForm` and `DGamma.R220OrderFreeNonVacuity.licensedPairLeafPrunedConfluence` instantiate the respective native theorems with checked premises and extract their conclusions.

## Positive results with the paper's independence

Both definitions are **inhabited on the two original 18-edge R214/R220 traces**. Neither implies the native replay hypothesis `TraceIndependent`. The new confluence proofs below bypass it, retaining the native requirement of exact local undo. This requirement matters: the printed Def. 51 alone admits the counterexamples below.

- **Def. 60, as printed** (1865–1885). `DGamma.R220Def60Applications.licensedPairWithPrintedDef60` (`639e48703`) gives the two `PrintedPairwise` proofs, ambient preservation by every defined application of the actual tapes' generators (`TraceNoAmbientWrites`), and the independently proved canonical form and endpoint comparison. The ambient type is not `Unit`. The distinction between the tape and the whole family matters: the monoids of (54) include a dormant provider stage that *does* write ambient state (`DGamma.R220PrintedIterator.dormantProviderWritesAmbient`, `0cb6d1c5e`).
- **Def. 19, exact on all of Γ** (598–606), **no ambient assumption**. `DGamma.R220Def19ExactNonVacuity.licensedPairExactDef19` (`e10283525`) checks every distinct pair of the six inserted owners on each tape. The total callback maps commute exactly on ambient state, owned rows and the remaining frame. The inverse laws hold in both directions at arbitrary origins and probes, including for unexecuted continuations. Registration requests have fixed tags; guarded insertion is a separate rule, not a callback.

### Part (2) without native all-origin replay

Both proofs keep the common origin, registration discipline, raw freshness, health, total provision and matched order-free A9 inputs above. They compare controls after certified Lemma 57 leaf pruning and the effect state on the original endpoints, using the same Lemma 56 map.

**Def. 60 and no ambient writes.** `DGamma.CP5Theorem73Reached.theorem73ConfluenceOrderFreePrinted` (`8e4cd442e`) returns exact ambient agreement and per-key equivalence on each owned table, including presence of every key. Its stronger native lemma `theorem73ConfluenceOrderFreeSilent` proves exact ordered rows and does not need independence at all. On the actual cuts, foreign steps preserve the owner's row and no effect changes the ambient state. Exact local undo restores the row when an episode closes. The final activations then agree by induction on the ranks of the committed providers. `DGamma.R220ReachedPrintedConfluence.licensedPairReachedPrintedConfluence` (`f41775846`) checks the application to R214/R220.

**Exact Def. 19, unrestricted ambient.** `DGamma.CP5Theorem73Exact.theorem73ConfluenceOrderFreeExact` (`3e7849600`) keeps exact ambient and ordered rows. This assumes a faithful common interpretation of the native operations as total paper maps: the initial state, reached cuts, single forward operations, local recovery and captured unload stacks read back correctly, foreign rows are framed, and matching cursors have compatible forward and inverse maps in the two name coordinates. The interpretation represents every local argument of a surviving Active accumulator. These are representation conditions, not claims that the endpoints coincide. Equation (18) lets the proof isolate and cancel each closed episode in the paper maps; (19) preserves the captured inverses at every argument needed to compare the surviving controls. No historical O-Insert is fired at a later cut. `DGamma.R220ExactConfluenceNonVacuity.licensedPairExactConfluence` (`27a23e8e9`) supplies those conditions on R214/R220.

### Part (1): constructing the common execution

In both repairs the search starts from the **originals**, not a supplied normal form. The proof removes closing episodes from one reference trace, rechecks the retained actions at their new cuts, and uses the resulting execution to show that the finite search has a legal candidate. The two originals supply registration permissions. The result records the retained occurrences and the least licensed execution under their precedence constraints and stable priorities. An empty word requires an empty retained list. This repairs the order in lines 2302–2305: priority never overrides a guard.

The **same selected execution** matches both originals: exact ambient state and ordered owner tables on the original endpoints, controls after the certified Lemma 57 withdrawals, with the accepted Lemma 56 map. Neither theorem asks for `TraceIndependent`, successful replay, a winning word, or endpoint agreement.

**Def. 60 and no ambient writes.** `DGamma.CP5Theorem73ReachedPart1.theorem73CanonicalOrderFreePrinted` (`9ac6ba8c7`) uses the right trace as reference. The native exact undo and `TraceNoAmbientWrites` suffice: at each retained step the proof reconstructs the owner's input and committed dependencies. It transfers silence to the copied generators and compares the selected execution with the projection. The printed independence proofs need not be used, and no weakening to key equivalence is necessary. `DGamma.R220ReachedPrintedCanonical.licensedPairReachedCanonicalEndpoints` applies this theorem directly to R214/R220. Separately, `DGamma.R220ReachedSelectedNonVacuity.licensedPairReachedSelected` (`d701edc09`) checks the selection comparison starting from the noncanonical R214 ordering.

**Exact Def. 19, unrestricted ambient.** `DGamma.CP5Theorem73ExactCanonical.theorem73CanonicalOrderFreeExact` (`55764ed86`, strengthened result `96a57fe09`) uses the left trace as reference. In addition to the Part (2) interpretation, it requires the original left forward callbacks to succeed on every typed capability and local input (`TotalNativeStep`), not just provision totality. One interpretation of the original action alphabet (`ExactUniformNative`, `ExactSeedCoordinates`) must read back each checked advance at legal cuts, agree with the source encoding and cursor meanings, and represent every argument of the saved Active inverses. These conditions concern individual operations, not the outcome of the search. They allow the proof to cancel discarded effects on Γ and recheck the retained native moves without replaying historical row resets. `DGamma.R220ExactPart1EndpointsNonVacuity.licensedPairExactCanonicalEndpoints` instantiates the result on R214/R220; `pairExactCanonicalRetainedWord` recovers the R214 inventory, and `pairExactCanonicalHasStep` rules out an empty execution on this pair.

### Why neither implication to native replay holds

**Def. 60, even with `Unit` ambient.** `DGamma.CP5Def60UnitCounterexample.def60UnitCounterexample` (`4e4c83ff6`, integrated with `PrintedPairwise` in `fbcba69ae`) checks a quiescent six-edge trace. B changes a bit that determines whether A's inverse swaps two representations of one observable value. Both evaluations succeed. Applied to the same probe, the inverses return `Just True` and `Just False` at A's bound key. Def. 33 (938–950) identifies these payloads under that key's equivalence, and the controls in (53) agree. The native inverse test compares exact bindings (1660–1672). Removing unbound state cannot turn a key's equivalence into equality.

**Def. 19, even for total reversible effects.** `DGamma.CP5Def19ExactCounterexample.exactAdmissionRefuted` (`4630662b1`) checks a supplier that installs a service and a client whose callback ignores its required service and acts as identity. The effects satisfy (18)–(19). At the client's reached cut, the native test also applies the supplier's *historical O-Insert* to that cut's effect state. The resulting row reset erases the service, so the committed lookup is undefined. That reset is not an iterator generator in (54); the paper treats orchestration's effect part as identity (1936–1940).

These are counterexamples to the **proposed implications**, not pairs of executions with divergent endpoints. In particular, the second example does not rule out a direct proof using only guard-legal moves rather than the native all-origin replay test.

## Exact tables can diverge even with no ambient state

**The gap begins at recovery.** Def. 51, eq. (47) (1456–1478), requires `g(δ) ≃ γ` using Def. 33. Only Active tables contribute to that projection (1384–1392). Theorem 61, eq. (56) (1899–1907), needs `≈`, which compares *all* tables exactly. An inverse can meet (47) yet leave a binding in the table of a fiber that has finished unloading. L-Unload applies the accumulator and changes the lifecycle; it does not separately clear the table (1420–1434).

**A finite instance of the printed rules.** `DGamma.CP5Def60UnitPaperRules` (`c5fa525ae`) has Unit ambient and three possible roots. Old and New provide the same service and are never present together. A consumer depends on that service and supplies `Result`. Its sole iteration writes `False` when its own row is empty, otherwise negates the stored bit. The two bits are equivalent at `Result`. All inverses are identity. The writes are confined to the actor's table (Def. 48), and the iterations preserve the active-key projection at every probe, so identity is a witnessed inverse in the printed sense. The maps of distinct owners commute even **exactly**. In `DGamma.CP5Def60UnitTheoremCounterexample`, `callbackReadback` and `callbackIndependent` (`3d271efd8`) check the actual total callbacks against Def. 19 on all of Γ, including both inverse laws. This is independence, not exact recovery (`callbackNotEffStar`).

**Active rows, different representations.** Insert the consumer and Old, retire and remove Old, then insert New. One run activates Old and the consumer before retirement, lets Old leave, and unloads the consumer before unloading Old. The other skips those activations. Both then activate New and the consumer. The 17- and 9-step executions have the same five orchestration commands, total provision, no failures and quiet endpoints. The consumer ends with `True` on the first run and `False` on the second. Its controls and observations agree; no renaming makes the exact rows equal (`def60UnitTheoremCounterexample`, `refutePrintedUnitPart2`, `3497eddff`).

**Even the domains can differ.** Stop both runs immediately after removing Old. These 12- and 4-step prefixes are quiet. On one side the inactive consumer still owns `Result`; on the other no row contains that key. No value equivalence can repair a missing key. Support is empty, so a canonical run using only supported lifecycle steps can take only the four orchestration commands. Those commands leave the row empty. No child was registered and no name can be withdrawn by the reduction. `idleTableRefutation`, `refuteAPrimePart1/2` and `refuteBPrimePart1/2` (`e8ce25f51`, `d0ccaf56d`, `9a8cf78f9`) reject even preservation of the retained table domains, under Def. 60 or Def. 19, **if recovery is still read as in Def. 51**.

These examples do not refute an `≃`-only conclusion. They also do not apply to the mechanization's native `StepEffect`, which requires exact local undo. To preserve the tables of inactive owners, strengthening commutation alone is not enough: recovery must constrain those tables too.

## Which inverse probes matter for native control agreement?

`DGamma.CP5GuardLegalCounterexampleTheorem.guardLegalPart1Refuted` and `.guardLegalPart2Refuted` (`b8e580531`) separate a different issue. On two native six-edge root traces, the legal moves commute and the yielded inverses agree at every reachable probe. The effect endpoints are identical. The saved Active accumulators nevertheless disagree at an unreachable ambient input, so the phase-1 control comparison fails under every name map. Restricting both the origins and the inverse **arguments** to reached cuts loses the extensional comparison of function fields in (53). This does **not** refute Def. 19: `guardedExampleFailsFullDef19` rejects (19) on the same pair.

## Runtime correspondence (checked against cordiverse/cordis `main` 1a5b965, 2026-12-17)

- The 73(1) scenario is the behaviour of open issue cordiverse/cordis#358: disposing a provider and re-plugging it while a consumer delays the old instance's unload leaves the new provider `FAILED`, the consumer `PENDING` and the service absent (`provide` rejects the key still held by the unloading fiber). PR #359 proposes admitting the replacement while the old fiber is `UNLOADING`, i.e. the key-release ordering the repaired canonical form places before the conflicting birth.
- The Def. 51 gap has no runtime counterpart in the built-in effects: `ctx.provide` installs a disposer that deletes the row, so the implementation performs the exact local undo the positive theorems require; user-written `ctx.effect` disposers are not checked by the framework.
- The ambient divergence of 73(2) is outside what the framework can observe; the paper claims Def. 60 governs effects that meet in the ambient state (line 1450), which Def. 60's ≃ cannot do.

## Definition 32: specify the function space in the recursive equation

Equation (31) (lines 896–924) cannot be interpreted as a nonempty total type with *all* endomaps as accumulators: with `Σ = Bool`, let an accumulator at input `x` return a context whose coeffect is the negation of the coeffect observed by applying `x`'s accumulator to `x`. Packaging that accumulator and probing it with its own package produces `b = not b` (`noUnrestrictedFold`). The guard in `DGamma.Section3Context` instead takes depth zero to be unobservable and depth `n+1` to expose `Σ`, a depth-`n` child and a depth-`n` map with compatible restrictions. Truncation keeps the *outer* `Σ`; `towerLower` would discard that layer and make the limit's projected current state equal to the original family. The inverse limit gives the three projections and a constructor inverse at every observation. `DGamma.Section3ContextEffects` interprets depth-preserving effects and their yielded inverses on this same carrier, checks Definition 12's two tracking equations and Theorem 15's recovery invariant, and lifts table operations without hiding their partiality. This is a guarded reading of (31), not a claim about a fixed point in a category with unrestricted arrows.
