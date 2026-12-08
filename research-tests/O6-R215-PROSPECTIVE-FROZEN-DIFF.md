# R215 prospective frozen-source dossier — TEXT ONLY, NOT AUTHORIZED TO APPLY
Option 3, not an external-input or theorem hypothesis revision. Candidate A below is a **retirement of a falsified value**, not the repair itself. Do not edit any protected byte until separate owner authorization for exact preimages and after-images. R215 did not build this proposal.
## Pins / callers
- `research/DGamma/CP5ConfluenceCrossTraceSpike.idr`: Git blob `acecc3f6721d01d62db68da0d2bf4830c75ef99e`, 35212 B, SHA-256 `666d18626e49cbb0d6ac2f7624fe9f6b3519d539dbb574670f420bacd9fc69bb`, 100 historical recursive module importers. Exact reverse lists in the archive `prospective-reverse-closure.json`.
- `research/DGamma/CP5ConfluenceCanonicalSortSpike.idr`: Git blob `4505f66609f7f80d53b9368a08f09dc079a11663`, 350464 B, SHA-256 `eb0ab7b95779a4b44360b222030e7aa0f8d134c17ea4d2dfa98f3306e135df1b`, 264 historical recursive module importers. Exact reverse lists in the archive `prospective-reverse-closure.json`.
- `research/DGamma/CP5O19SurfaceSpike.idr`: Git blob `6959d9999510a0c9d29ef7ec5be3c2fb90306770`, 43401 B, SHA-256 `da358a498847ed06b666c1e1d42fffed10afc7d6f699c94e4681d7b302ff5561`, 209 historical recursive module importers. Exact reverse lists in the archive `prospective-reverse-closure.json`.
- `research/DGamma/CP5ConfluenceRenamingCompositionSpike.idr`: Git blob `49f329f049b99e66ada531c0b3d912fb009f8a58`, 201108 B, SHA-256 `833bd3450bc8a4214e0334fd2ad95d7f837bc636f40f2e33c408333395602713`, 240 historical recursive module importers. Exact reverse lists in the archive `prospective-reverse-closure.json`.
- `src/DGamma/CP3.idr`: Git blob `eeaa70aa4414648bb2a1173d58244267997d16d7`, 384684 B, SHA-256 `0aa65041e36342a831b24a231e4d68eb74ffa17cf93e56e84b668ae4f19b95ba`, 531 historical recursive module importers. Exact reverse lists in the archive `prospective-reverse-closure.json`.

Old value use audit at the pinned base (all source hits; R189 is a direct caller):
    7478677411175fd1302c850ea86a401ce2411651:research-tests/DGamma/R189O19OperationalAssemblyPositive.idr:46:  operationalAdjacentBlockSwapSpike r45NameEq r45KeyEq r45Protocol r182SwapZeroOne
    7478677411175fd1302c850ea86a401ce2411651:research/DGamma/CP5ConfluenceCrossTraceSpike.idr:30:0 operationalAdjacentBlockSwapSpike :
    7478677411175fd1302c850ea86a401ce2411651:research/DGamma/CP5ConfluenceCrossTraceSpike.idr:46:operationalAdjacentBlockSwapSpike nameEq keyEq protocol orderSwap sourceTrace sourceBlocks sourcePremises sourceUnique applicableSafety =

## Candidate A — `research/DGamma/CP5ConfluenceCrossTraceSpike.idr:25–47`, declaration-slice SHA-256 `0adb01791231c01545deb10ec58f6f7189de34d79c68edbc76b5d6ef4ad8a617`
Reason: the old exact universal is uninhabited on the licensed R214 fixture; supplying `LegacyActorOnly` merely changes the claim. Preserve the exact old telescope as a historic **Type**, explicitly bind inferred parameters, remove only the unavailable value and obsolete RHS. Existing R214b A04 remains untouched as the independent checked negation of the old explicit telescope. No new hole, no support premise, no silent weakening.

**BEFORE (verbatim):**
```idris
||| Exact one-step operational producer.  Its proof must enumerate the finite
||| Cartesian crossing of the two located blocks, derive early applicability and
||| orientation-specific premises from the current bundle/safety, invoke the
||| four local diamonds, and splice every `AdjacentSwapResult`.
public export
0 operationalAdjacentBlockSwapSpike :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} ->
  (orderSwap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} ->
  (sourceTrace : Transitions initial sourceFinal) ->
  (sourceBlocks : ActorBlockDecomposition name key world error value nameEq keyEq
    sourceOrder sourceTrace) ->
  (sourcePremises : ReplayInvariantBundle name key world error value protocol
    nameEq keyEq sourceTrace) ->
  (0 sourceUnique : UniqueRawNameInsertions name key world error value nameEq keyEq sourceTrace) ->
  (applicableSafety : AdjacentActorSwapSafety name key world error value protocol nameEq
    keyEq orderSwap sourceTrace sourceBlocks sourcePremises) ->
  OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq
    orderSwap sourceTrace sourceBlocks sourcePremises applicableSafety
operationalAdjacentBlockSwapSpike nameEq keyEq protocol orderSwap sourceTrace sourceBlocks sourcePremises sourceUnique applicableSafety =
  o19ActualOperationalBlockSwap nameEq keyEq protocol orderSwap sourceTrace sourceBlocks sourcePremises applicableSafety sourceUnique
```

**AFTER (exact candidate text, not applied):**
```idris
||| Historic O19 obligation, refuted by DGamma.R214bPairClosed.r214bOldProducerDenied.
||| A type, not an available producer or additional hypothesis.
public export
0 HistoricalOperationalAdjacentBlockSwapObligation : Type
HistoricalOperationalAdjacentBlockSwapObligation =
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} ->
  (orderSwap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} ->
  (sourceTrace : Transitions initial sourceFinal) ->
  (sourceBlocks : ActorBlockDecomposition name key world error value nameEq keyEq
    sourceOrder sourceTrace) ->
  (sourcePremises : ReplayInvariantBundle name key world error value protocol
    nameEq keyEq sourceTrace) ->
  (0 sourceUnique : UniqueRawNameInsertions name key world error value nameEq keyEq sourceTrace) ->
  (applicableSafety : AdjacentActorSwapSafety name key world error value protocol nameEq
    keyEq orderSwap sourceTrace sourceBlocks sourcePremises) ->
  OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq
    orderSwap sourceTrace sourceBlocks sourcePremises applicableSafety
```

Compatibility risk: public value is retired (external users may exist); the historical type is not an alias for an inhabitant. R189 must not be reported passing: one direct use of the retired API plus its separate call to a now-restricted producer. Removing the mismatch may expose other previously blocked errors. Reverse-validate the entire CrossTrace importer closure, keep both negative authority sources, and independently compare the explicit telescope against A04. This alone does not close either CrossTrace hole. Candidate A is a standalone textual retirement, not a merge-ready closure patch.

## The declarations whose repair is not yet a candidate edit
Leave CanonicalSort, O19Surface, the selector wrapper, and all hole bodies byte-identical in Candidate A. A new certificate family may remain in the companion; there is no evidence requiring edits to `OperationalAdjacentBlockSwap` fields, `CertifiedActorPermutation` or `OperationalActorPermutation`. The latter should receive the already indexed native result, not a pure path. No replacement source for unfinished proofs is proposed.

`research/DGamma/CP5ConfluenceCanonicalSortSpike.idr:3928–3945` · SHA-256 `08dc89b05f8a23cadea24811c967ad72aa13d68f34078f727d0b2e1190c046a0` · **BEFORE = AFTER** (unchanged for this candidate):

```idris
public export
0 sortClosingFreeTraceSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq trace ->
  ClosingFreeTraceShape name key world error value nameEq keyEq trace ->
  (ordering : SupportOrderingCapital name key world error value nameEq keyEq
    finalState) ->
  (0 uniqueInsertions : UniqueRawNameInsertions name key world error value
    nameEq keyEq trace) ->
  SortedClosingFreeTrace name key world error value protocol nameEq keyEq trace
    ordering
sortClosingFreeTraceSpike = ?sortClosingFreeTraceSpike_rhs

||| A retired endpoint entry cannot occur in the executable least support set.
||| The fixed-point equation exposes retirement before any parent/provider test.
```

`research/DGamma/CP5ConfluenceCrossTraceSpike.idr:276–300` · SHA-256 `5656e2f7ec2d890a7a5def3551598dd0c6e356df31e7bcb9143e652a37136c8d` · **BEFORE = AFTER** (unchanged for this candidate):

```idris
public export
0 selectOperationalCanonicalPermutationSpike :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace) ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq leftTrace) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq rightTrace) ->
  (0 leftRightGeneratedMatched : GeneratedOrchestrationMatched name key world error value nameEq
    leftTrace rightTrace (generatedGenerationBijection sameInputs)) ->
  (matching : MappedCanonicalSupportOrders name key world error value protocol
    nameEq keyEq leftTrace rightTrace
    (currentNameBijection (endpointRenaming sameInputs))
    (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)) ->
  CertifiedOperationalCanonicalPermutation name key world error value protocol
    nameEq keyEq leftTrace rightTrace sameInputs leftCapital rightCapital matching
selectOperationalCanonicalPermutationSpike =
  ?selectOperationalCanonicalPermutationSpike_rhs
```

`research/DGamma/CP5ConfluenceCrossTraceSpike.idr:536–562` · SHA-256 `8d65f4a8a79f09189de8ee2ba36415359f83078ddc211264a09df1667652eaef` · **BEFORE = AFTER** (unchanged for this candidate):

```idris
public export
0 canonicalSchedulesConvergeSpike :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace) ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq leftTrace) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq rightTrace) ->
  (0 leftRightGeneratedMatched : GeneratedOrchestrationMatched name key world error value nameEq
    leftTrace rightTrace (generatedGenerationBijection sameInputs)) ->
  {matching : MappedCanonicalSupportOrders name key world error value protocol
    nameEq keyEq leftTrace rightTrace
    (currentNameBijection (endpointRenaming sameInputs))
    (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)} ->
  (operational : CertifiedOperationalCanonicalPermutation name key world error
    value protocol nameEq keyEq leftTrace rightTrace sameInputs leftCapital
      rightCapital matching) ->
  CanonicalConvergenceResult name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital rightCapital operational
canonicalSchedulesConvergeSpike = ?canonicalSchedulesConvergeSpike_rhs
```

`research/DGamma/CP5O19SurfaceSpike.idr:742–759` · SHA-256 `99c0c5891045741fe61aa64d5815e0e6b9d01701f7a1fc9d613584c0752664f1` · **BEFORE = AFTER** (unchanged for this candidate):

```idris
public export
record MappedCanonicalSupportOrders
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, leftFinal, rightFinal : SystemState name key value world error}
  (leftTrace : Transitions initial leftFinal)
  (rightTrace : Transitions initial rightFinal)
  (renaming : NameBijection name)
  (leftSchedule : CanonicalSchedule name key world error value protocol nameEq
    keyEq leftTrace)
  (rightSchedule : CanonicalSchedule name key world error value protocol nameEq
    keyEq rightTrace) where
  constructor MkMappedCanonicalSupportOrders
  0 leftSupportMapped : (n : name) -> Elem n (supportOrder leftSchedule) ->
    Elem (renameForward renaming n) (supportOrder rightSchedule)
  0 rightSupportMapped : (n : name) -> Elem n (supportOrder rightSchedule) ->
    Elem (renameBackward renaming n) (supportOrder leftSchedule)
```

`research/DGamma/CP5ConfluenceRenamingCompositionSpike.idr:2702–2737` SHA-256 `ad03d55ce8b004c1b4a88dc748a180fe5965b0ad01e115fbb15e306d98cf977d` · **BEFORE = AFTER** (unchanged fourth hole):

```idris
public export
0 replayedCanonicalToOriginalEndpointSpike :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal, replayedLeftFinal :
    SystemState name key value world error} ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace) ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq leftTrace) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq rightTrace) ->
  (0 leftRightGeneratedMatched : GeneratedOrchestrationMatched name key world error value nameEq
    leftTrace rightTrace (generatedGenerationBijection sameInputs)) ->
  AcceptedDeletionScannerCapital name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital rightCapital ->
  (replayedLeftTrace : Transitions initial replayedLeftFinal) ->
  RelationalReplayCorrespondence name key world error value
    (canonicalTrace (canonicalSchedule leftCapital)) replayedLeftTrace ->
  RelationalReplayEndpoint name key world error value nameEq keyEq
    (canonicalFinal (canonicalSchedule leftCapital)) replayedLeftFinal ->
  (replayedOccurrences : ActionRegistrationReplayCorrespondence name key world
    error value (canonicalTrace (canonicalSchedule leftCapital))
      replayedLeftTrace) ->
  ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital replayedLeftTrace
      replayedOccurrences rightCapital ->
  SystemEquivalentByRenamingModuloVestigial name key world error value nameEq
    keyEq (generatedRegistrationTree sameInputs)
    (currentNameBijection (endpointRenaming sameInputs))
replayedCanonicalToOriginalEndpointSpike =
  ?replayedCanonicalToOriginalEndpointSpike_rhs
```

`research-tests/DGamma/R189O19OperationalAssemblyPositive.idr:24–48` · source SHA-256 `278581584881febd5b0a2e176fda9788eae9b97acb1ebf0f645cb377356186bb` · slice SHA-256 `48ca0cb1886be7242aaae0ebe69a3d407acd3313d00ec93fb0a55d5000f4f0ec` · **BEFORE = AFTER** for this candidate (caller fixes not proposed without native evidence):

```idris
||| Concrete no-oracle integration regression on the genuine independent
||| two-component six-transition trace. The result owns a NONEMPTY WHOLE
||| derivation, full reached decomposition and actual external relation.
export
0 r189IndependentOperationalSwap :
  OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value
    r45Protocol r45NameEq r45KeyEq r182SwapZeroOne (r182IndependentTrace False)
    r182IndependentDecomposition r182IndependentBundle r182IndependentSafety
r189IndependentOperationalSwap =
  o19ActualOperationalBlockSwap r45NameEq r45KeyEq r45Protocol r182SwapZeroOne
    (r182IndependentTrace False) r182IndependentDecomposition r182IndependentBundle
    r182IndependentSafety r182IndependentUnique

||| Same genuine six-transition trace through the now-CLOSED public O19
||| producer. This checks its original signature and the unique/safety
||| argument order, independently of the direct assembler regression above.
export
0 r189IndependentPublicSwap :
  OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value
    r45Protocol r45NameEq r45KeyEq r182SwapZeroOne (r182IndependentTrace False)
    r182IndependentDecomposition r182IndependentBundle r182IndependentSafety
r189IndependentPublicSwap =
  operationalAdjacentBlockSwapSpike r45NameEq r45KeyEq r45Protocol r182SwapZeroOne
    (r182IndependentTrace False) r182IndependentDecomposition r182IndependentBundle
    r182IndependentUnique r182IndependentSafety
```

## Missing producer pieces (outside Candidate A)
1. `LeftBearingTargetOrder` compares the LEFT capital’s native mark on its support order and on the inverse-renamed right support order. The checked sufficient shared-anchor route needs strict monotonicity on those two projections; X04–X10 derive exact native occurrence correspondence and positions, **not block-owner provenance or the target monotonicity**. Equal segmentation is stronger than needed. Do not add a proof argument to Theorem 73 or generic sort clients. At capital construction, investigate carrying an owned ordered anchor certificate and a compatible target selection/topological linearization of Eq. 62 augmented by authenticated root-order edges. Cross-trace ownership still needs proof; storing two independent anchor certificates alone does not synchronize their owner maps. If selecting a different common target, preserve Eq. 62 on both reachability sides; acyclicity of the combined relation is not immediate from equality of carrier.
2. Re-scan actual native bodies at **each reached cut** and prove the selected fresh marks agree where needed with initial marks; same global external word does not control assignment to bodies. Recompute selection-specific Eq. 62, zero gap, early application, child guards, rank and safety, not manufactured by structural freeness. A right-attached restricted branch is checked; left-attached native row replay/provenance and arbitrary expanded free/free rows are not all closed. No A04 universal retry.
3. **A9 child-release anchor route (supervisor steering, X26 checked local kernel):** for every nonempty left native forced tail from `[]`, the first edge cannot be a same-bundle control or barrier-only Insert: `firstForcedHeadOwnedRelease` returns the exact Root Insert and actual in-core `AttachedRelease`, including its `ChildOf(owner)` source lookup. Push that release to an original `LocatedGeneratedOrchestration` via actual occurrence correspondence (generated birth matching alone does not transport Remove), with exact matching current-generation scan/ordinal and parent metadata. Prove the relevant canonical→original release order, not a globally assumed preservation of all internal control order. Apply original A9 `generatedOrderPreserved` + `generatedForwardGeneration` + `generatedForwardKind` (and inverses where needed). On the right, prove the generated removal still has the mapped supported parent and retained/placed representation inside that actor's native core, or another valid fact implying owner order; transport through original→canonical deletion/grouping and show right roster monotonicity on LEFT marks. No assumption of A9 on produced runs. This route needs neither matching right tail tags nor equal segmentation. An apparent reversal of actual matched child-control anchors would generally violate A9 original strict order. No Option 3 counterexample claimed.
4. R189 migration not in Candidate A: the original closed R182 fixture dependencies currently import BROKEN CrossTrace, so a new restricted concrete twin could not be admitted. Sources `R182O19RevisedSafetyPositive`, `R182O19ActualCrossingPositive` and `R182O19RevisedSafetyNegative` are inherited blocked. Native P25 was never started. Re-use genuine R211 checked twin (on a different source) for coverage, not as the exact R189 result; fixture repair needs separate approval and positive re-validation.
5. Preserve exact `SameExternalOrchestration` and `SameOrchestrationModuloGenerated`. No scalar phase proxy, bare boolean list or output tuple may count as native `WholeBlockSwapDerivation`. A later patch needs all edited declarations at exact bytes, reverse closure, fresh package and all admitted schedules, a fresh proof gate and owner approval (including hole changes if any). Four-hole census is unchanged here.
