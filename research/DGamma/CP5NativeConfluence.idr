module DGamma.CP5NativeConfluence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5NativeCanonicalDomain
import DGamma.CP5NativeEndpointFrame
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5NativeEpisodeProjectedAlignment
import DGamma.CP5NativeReductionPruning
import DGamma.CP5NativeReplayFromTrace

import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5VestigialPruning
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Compare the actual endpoints by both native observations, using one
||| accepted Lemma 56 map. Only the original effect spines are paired.
0 nativeFrameConfluence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  NativeEpisodeInputs protocol inputs ->
  (frameL : NativeEndpointFrame {protocol} {nameEq} {keyEq} left) ->
  (frameR : NativeEndpointFrame {protocol} {nameEq} {keyEq} right) ->
  (rho : NameBijection name **
    (SystemEquivalentByRenaming name key world error value nameEq keyEq rho (frameFinal frameL) (frameFinal frameR),
     L3R64MappedProjectedCut rho (projectEffectState @{nameEq} (frameFinal frameL))
       (projectEffectState @{nameEq} (frameFinal frameR))))
nativeFrameConfluence {key} {value} {nameEq} {keyEq} inputs cap frameL frameR =
  case nativeFrameProjectedCut inputs cap frameL frameR of
    exact => (currentNameBijection (endpointRenaming inputs) **
      (MkSystemEquivalentByRenaming (cutAmbient exact)
        (\actor, wanted => readLookup wanted
          (effectTables (projectEffectState @{nameEq} (frameFinal frameL)) actor)
          (effectTables (projectEffectState @{nameEq} (frameFinal frameR))
            (renameForward (currentNameBijection (endpointRenaming inputs)) actor))
          (cutRows exact actor))
        (nativeFrameControls inputs cap frameL frameR), exact))
  where
    0 readLookup : (wanted : key) -> (a, b : CoeffectContext key value) -> bindings a = bindings b ->
      lookupBinding @{keyEq} wanted a = lookupBinding @{keyEq} wanted b
    readLookup wanted (MkCoeffectContext entries _) (MkCoeffectContext others _) rows =
      cong (lookupEntries @{keyEq} wanted) rows

||| Native Theorem 73(2) (2306–2307, proof 2351–2365). The supplied schedules
||| use guard-preserving placement; the comparison is of their *canonical*
||| endpoints. Their original capital includes the existing exact native
||| `TraceIndependent`. `GeneratedOrchestrationMatched` is an explicit
||| extra premise beyond CP3's `SameOrchestrationModuloGenerated`. One Lemma 56 map witnesses endpoint ≃ (via full
||| renamed runtime controls and coeffect lookups) and exact native ≈
||| (ambient state and ordered owner tables). No realized block permutation,
||| same-order replay, or equivalence of the unreduced registries is assumed.
export
0 nativeTheorem73Part2 :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (capitalL : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (capitalR : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right
    (generatedGenerationBijection inputs)) ->
  (rho : NameBijection name **
    (SystemEquivalentByRenaming name key world error value nameEq keyEq rho
      (canonicalFinal (canonicalSchedule capitalL)) (canonicalFinal (canonicalSchedule capitalR)),
     L3R64MappedProjectedCut rho
      (projectEffectState @{nameEq} (canonicalFinal (canonicalSchedule capitalL)))
      (projectEffectState @{nameEq} (canonicalFinal (canonicalSchedule capitalR)))))
nativeTheorem73Part2 nameEq keyEq protocol left right inputs capitalL capitalR uniqueL uniqueR matched =
  nativeFrameConfluence inputs
    (MkNativeEpisodeInputs (chainReplayCapital (capitalPremises capitalL))
      (chainReplayCapital (capitalPremises capitalR)) uniqueL uniqueR (generatedOrchestrationForgetOrder matched))
    (nativeSortedFrame capitalL uniqueL) (nativeSortedFrame capitalR uniqueR)

||| The endpoint comparison in Theorem 73(2) is already established after
||| its Lemma 72 withdrawals (paper lines 2262–2299, 2351–2361). This theorem
||| computes those two actual reached endpoints from the originals and
||| proves exact ≃ and ≈ there. It does not assert that the reduced tapes
||| are sorted or can always be sorted into the guard-preserving grammar.
||| `GeneratedOrchestrationMatched` is extra to CP3's same-input witness.
export
0 nativeClosingFreeEndpointConfluence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (premisesL : CanonicalizationPremises name key world error value protocol nameEq keyEq left) ->
  (premisesR : CanonicalizationPremises name key world error value protocol nameEq keyEq right) ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right
    (generatedGenerationBijection inputs)) ->
  (rho : NameBijection name **
    let prunedL = reducedFinal (deleteAllClosingEpisodesSpike nameEq keyEq protocol left premisesL)
        prunedR = reducedFinal (deleteAllClosingEpisodesSpike nameEq keyEq protocol right premisesR)
    in (SystemEquivalentByRenaming name key world error value nameEq keyEq rho prunedL prunedR,
        L3R64MappedProjectedCut rho (projectEffectState @{nameEq} prunedL) (projectEffectState @{nameEq} prunedR)))
nativeClosingFreeEndpointConfluence nameEq keyEq protocol left right inputs premisesL premisesR uniqueL uniqueR matched =
  nativeFrameConfluence inputs
    (MkNativeEpisodeInputs (chainReplayCapital premisesL) (chainReplayCapital premisesR) uniqueL uniqueR
      (generatedOrchestrationForgetOrder matched))
    (nativeReductionFrame nameEq keyEq protocol left premisesL
      (deleteAllClosingEpisodesSpike nameEq keyEq protocol left premisesL) uniqueL)
    (nativeReductionFrame nameEq keyEq protocol right premisesR
      (deleteAllClosingEpisodesSpike nameEq keyEq protocol right premisesR) uniqueR)

||| Original-state ≈ for the native reading of Theorem 73(2). The ambient
||| state and ordered owner tables are compared exactly at the original
||| endpoints. Neither withdrawal, guard-preserving sorting, nor an original
||| control relation is a premise. The generated inputs are matched by the
||| CP3 registration correspondence and extra A9 (births and controls).
export
0 nativeTheorem73Part2OriginalEffects :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (0 alignedL : AlignedTransitions name key world error value nameEq keyEq left) ->
  (0 alignedR : AlignedTransitions name key world error value nameEq keyEq right) ->
  (0 disciplineL : RegistrationDiscipline protocol nameEq left) ->
  (0 disciplineR : RegistrationDiscipline protocol nameEq right) ->
  (0 wf : registryWellFormed @{nameEq} @{keyEq} initial = True) ->
  (0 empty : bindings (registry initial) = []) ->
  (0 quietL : quiet @{nameEq} @{keyEq} finalL = True) ->
  (0 quietR : quiet @{nameEq} @{keyEq} finalR = True) ->
  (0 noFailureL : noFailedFibers finalL = True) ->
  (0 noFailureR : noFailedFibers finalR = True) ->
  (0 totalL : TraceComponentsTotal nameEq keyEq left) ->
  (0 totalR : TraceComponentsTotal nameEq keyEq right) ->
  (0 independentL : TraceIndependent name key world error value keyEq left) ->
  (0 independentR : TraceIndependent name key world error value keyEq right) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right
    (generatedGenerationBijection inputs)) ->
  L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs))
    (projectEffectState @{nameEq} finalL) (projectEffectState @{nameEq} finalR)
nativeTheorem73Part2OriginalEffects nameEq keyEq protocol left right alignedL alignedR disciplineL disciplineR
    wf empty quietL quietR noFailureL noFailureR totalL totalR independentL independentR inputs uniqueL uniqueR matched =
  nativeOriginalProjectedCut inputs (MkNativeEpisodeInputs
    (nativeReplayFromTrace nameEq keyEq protocol left alignedL disciplineL wf empty quietL noFailureL totalL independentL)
    (nativeReplayFromTrace nameEq keyEq protocol right alignedR disciplineR wf empty quietR noFailureR totalR independentR)
    uniqueL uniqueR (generatedOrchestrationForgetOrder matched))

||| Transfer the coeffect observation of the original exact cut through
||| Lemma 72's effect frames; the controls refer to the reached endpoints.
0 nativeConfluenceObserved :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (rho : NameBijection name) ->
  {finalL, finalR, reachedL, reachedR : SystemState name key value world error} ->
  L3R64MappedProjectedCut rho (projectEffectState @{nameEq} finalL)
    (projectEffectState @{nameEq} finalR) ->
  EffectStateRelated keyEq (projectEffectState @{nameEq} finalL)
    (projectEffectState @{nameEq} reachedL) ->
  EffectStateRelated keyEq (projectEffectState @{nameEq} finalR)
    (projectEffectState @{nameEq} reachedR) ->
  ((actor : name) -> MaybeFiberRelatedBy rho
    (lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry reachedL))
    (lookupFiber {name} {key} {world} {error} {value} @{nameEq} (renameForward rho actor) (registry reachedR))) ->
  SystemEquivalentByRenaming name key world error value nameEq keyEq rho reachedL reachedR
nativeConfluenceObserved {key} {value} nameEq keyEq rho {reachedL} {reachedR}
    original leftFrame rightFrame controls =
  MkSystemEquivalentByRenaming
    (trans (sym (ambientExact leftFrame)) (trans (cutAmbient original) (ambientExact rightFrame)))
    (\actor, wanted => readLookup wanted
      (effectTables (projectEffectState @{nameEq} reachedL) actor)
      (effectTables (projectEffectState @{nameEq} reachedR) (renameForward rho actor))
      (trans (sym (tablesExact leftFrame actor))
        (trans (cutRows original actor) (tablesExact rightFrame (renameForward rho actor)))))
    controls
  where
    0 readLookup : (wanted : key) -> (a, b : CoeffectContext key value) -> bindings a = bindings b ->
      lookupBinding @{keyEq} wanted a = lookupBinding @{keyEq} wanted b
    readLookup wanted (MkCoeffectContext entries _) (MkCoeffectContext others _) rows =
      cong (lookupEntries @{keyEq} wanted) rows

||| Compare controls on the two intermediate registries, then transport that
||| comparison to the reached states. Each same-name bridge is proved by the
||| caller; endpoint frame data alone is not a pruning witness.
0 nativeObserveThroughFrames :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  NativeEpisodeInputs protocol inputs ->
  (frameL : NativeEndpointFrame {protocol} {nameEq} {keyEq} left) ->
  (frameR : NativeEndpointFrame {protocol} {nameEq} {keyEq} right) ->
  (intermediateL, intermediateR : SystemState name key value world error) ->
  SystemEquivalent name key world error value nameEq keyEq (frameFinal frameL) intermediateL ->
  SystemEquivalent name key world error value nameEq keyEq (frameFinal frameR) intermediateR ->
  L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs))
    (projectEffectState @{nameEq} finalL) (projectEffectState @{nameEq} finalR) ->
  SystemEquivalentByRenaming name key world error value nameEq keyEq
    (currentNameBijection (endpointRenaming inputs)) (frameFinal frameL) (frameFinal frameR)
nativeObserveThroughFrames {nameEq} {keyEq} inputs episodes frameL frameR intermediateL intermediateR bridgeL bridgeR exact =
  nativeConfluenceObserved nameEq keyEq (currentNameBijection (endpointRenaming inputs)) exact
    (endpointEffectsEquivalent (frameEndpoint frameL)) (endpointEffectsEquivalent (frameEndpoint frameR))
    (\actor => nativeControlTransport (currentNameBijection (endpointRenaming inputs))
      (controlPointwise (controlsEquivalent bridgeL) actor)
      (nativeFrameControls inputs episodes
        (nativeRetargetFrame frameL intermediateL bridgeL) (nativeRetargetFrame frameR intermediateR bridgeR) actor)
      (fiberControlMaybeSymmetric (controlPointwise (controlsEquivalent bridgeR)
        (renameForward (currentNameBijection (endpointRenaming inputs)) actor))))

||| The actual Lemma-57 leaf removals preserve the original ordered tables:
||| a selected resident has an empty row, and every other lookup is unchanged.
||| Combine this with the deletion frame and the proved same-name control bridge.
0 nativeBridgeToPruning :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {original, reached : SystemState name key value world error} ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq original reached) ->
  (pruning : NativeReductionPruning name key world error value nameEq keyEq original reached endpoint) ->
  SystemEquivalent name key world error value nameEq keyEq reached
    (MkSystemState (worldState original) (prunedRegistry (reductionPruned pruning)))
nativeBridgeToPruning {name} {key} {world} {error} {value} {nameEq} {original} {reached} endpoint pruning =
  MkSystemEquivalent
    (MkEffectStateRelated (sym (ambientExact (endpointEffectsEquivalent endpoint)))
      (\actor => trans (sym (tablesExact (endpointEffectsEquivalent endpoint) actor)) (rows actor)))
    (MkControlEquivalent (\actor => fiberControlMaybeSymmetric (reductionPrunedControls pruning actor)))
  where
    0 pruned : SystemState name key value world error
    pruned = MkSystemState (worldState original) (prunedRegistry (reductionPruned pruning))

    0 stored : Maybe (Fiber name key value world error) -> List (Binding key value)
    stored Nothing = []
    stored (Just fiber) = bindings (ownedValues (fiberTable fiber))

    0 rowAt : (state : SystemState name key value world error) -> (actor : name) ->
      (seen : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} actor (registry state) = seen ->
      bindings (effectTables (projectEffectState @{nameEq} state) actor) = stored seen
    rowAt state actor Nothing found = rewrite found in Refl
    rowAt state actor (Just fiber) found = rewrite found in Refl

    0 emptyBefore : (actor : name) -> WithdrawnNameResult nameEq actor original reached ->
      bindings (effectTables (projectEffectState @{nameEq} original) actor) = []
    emptyBefore actor (NameAlreadyAbsent absent _) = rowAt original actor Nothing absent
    emptyBefore actor (VestigialNameWithdrawn fiber found _ _ empty _) =
      trans (rowAt original actor (Just fiber) found) empty

    0 rows : (actor : name) -> bindings (effectTables (projectEffectState @{nameEq} original) actor) =
      bindings (effectTables (projectEffectState @{nameEq} pruned) actor)
    rows actor = case isElem @{nameEq} actor (endpointWithdrawnNames endpoint) of
      Yes selected => trans (emptyBefore actor (endpointNamesWithdrawn endpoint actor selected))
        (sym (rowAt pruned actor Nothing (prunedMissing (reductionPruned pruning) actor selected)))
      No outside => compare actor outside (lookupFiber @{nameEq} actor (registry original)) Refl
      where
        0 compare : (actor : name) -> Not (Elem actor (endpointWithdrawnNames endpoint)) ->
          (seen : Maybe (Fiber name key value world error)) -> lookupFiber @{nameEq} actor (registry original) = seen ->
          bindings (effectTables (projectEffectState @{nameEq} original) actor) =
            bindings (effectTables (projectEffectState @{nameEq} pruned) actor)
        compare actor outside seen originalFound = trans (rowAt original actor seen originalFound)
          (sym (rowAt pruned actor seen (trans (pruningLookupOutside (pruningSteps (reductionPruned pruning)) actor outside) originalFound)))

||| Native Theorem 73(2) directly from the original traces. Under the one
||| accepted Lemma 56 map, ≈ compares the original ambient states and ordered
||| owner tables, while ≃ compares controls and coeffect lookups at the
||| computed closing-deletion endpoints. The controls pass through actual
||| Lemma 57 prunings (lines 1783–1793) of exactly the withdrawal lists, skipping
||| names already absent. No deletion capital or schedule is an input.
0 nativeTheorem73Part2PrunedPaired :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (0 alignedL : AlignedTransitions name key world error value nameEq keyEq left) ->
  (0 alignedR : AlignedTransitions name key world error value nameEq keyEq right) ->
  (0 disciplineL : RegistrationDiscipline protocol nameEq left) ->
  (0 disciplineR : RegistrationDiscipline protocol nameEq right) ->
  (0 wf : registryWellFormed @{nameEq} @{keyEq} initial = True) ->
  (0 empty : bindings (registry initial) = []) ->
  (0 quietL : quiet @{nameEq} @{keyEq} finalL = True) ->
  (0 quietR : quiet @{nameEq} @{keyEq} finalR = True) ->
  (0 noFailureL : noFailedFibers finalL = True) ->
  (0 noFailureR : noFailedFibers finalR = True) ->
  (0 totalL : TraceComponentsTotal nameEq keyEq left) ->
  (0 totalR : TraceComponentsTotal nameEq keyEq right) ->
  (0 independentL : TraceIndependent name key world error value keyEq left) ->
  (0 independentR : TraceIndependent name key world error value keyEq right) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 paired : GeneratedOrchestrationPaired name key world error value nameEq left right
    (generatedGenerationBijection inputs)) ->
  let rho = currentNameBijection (endpointRenaming inputs)
      closedL = deleteAllClosingEpisodesSpike nameEq keyEq protocol left
        (MkCanonicalizationPremises (nativeReplayFromTrace nameEq keyEq protocol left
          alignedL disciplineL wf empty quietL noFailureL totalL independentL))
      closedR = deleteAllClosingEpisodesSpike nameEq keyEq protocol right
        (MkCanonicalizationPremises (nativeReplayFromTrace nameEq keyEq protocol right
          alignedR disciplineR wf empty quietR noFailureR totalR independentR))
  in (L3R64MappedProjectedCut rho (projectEffectState @{nameEq} finalL) (projectEffectState @{nameEq} finalR),
      SystemEquivalentByRenaming name key world error value nameEq keyEq rho (reducedFinal closedL) (reducedFinal closedR),
      NativeReductionPruning name key world error value nameEq keyEq finalL (reducedFinal closedL) (cumulativeEndpoint closedL),
      NativeReductionPruning name key world error value nameEq keyEq finalR (reducedFinal closedR) (cumulativeEndpoint closedR))
nativeTheorem73Part2PrunedPaired {name} {key} {world} {error} {value} nameEq keyEq protocol {finalL} {finalR}
    left right alignedL alignedR disciplineL disciplineR wf empty quietL quietR noFailureL noFailureR
    totalL totalR independentL independentR inputs uniqueL uniqueR paired =
  (exact,
   nativeObserveThroughFrames inputs episodes
     (nativeReductionFrame nameEq keyEq protocol left premisesL closedL uniqueL)
     (nativeReductionFrame nameEq keyEq protocol right premisesR closedR uniqueR)
     (MkSystemState (worldState finalL) (prunedRegistry (reductionPruned pruningL)))
     (MkSystemState (worldState finalR) (prunedRegistry (reductionPruned pruningR)))
     (nativeBridgeToPruning (cumulativeEndpoint closedL) pruningL)
     (nativeBridgeToPruning (cumulativeEndpoint closedR) pruningR) exact,
   pruningL, pruningR)
  where
    0 premisesL : CanonicalizationPremises name key world error value protocol nameEq keyEq left
    premisesL = MkCanonicalizationPremises (nativeReplayFromTrace nameEq keyEq protocol left
      alignedL disciplineL wf empty quietL noFailureL totalL independentL)

    0 premisesR : CanonicalizationPremises name key world error value protocol nameEq keyEq right
    premisesR = MkCanonicalizationPremises (nativeReplayFromTrace nameEq keyEq protocol right
      alignedR disciplineR wf empty quietR noFailureR totalR independentR)

    0 closedL : ClosingFreeReduction name key world error value protocol nameEq keyEq left
    closedL = deleteAllClosingEpisodesSpike nameEq keyEq protocol left premisesL

    0 closedR : ClosingFreeReduction name key world error value protocol nameEq keyEq right
    closedR = deleteAllClosingEpisodesSpike nameEq keyEq protocol right premisesR

    0 pruningL : NativeReductionPruning name key world error value nameEq keyEq finalL (reducedFinal closedL) (cumulativeEndpoint closedL)
    pruningL = nativeReductionPruning nameEq keyEq protocol left premisesL closedL

    0 pruningR : NativeReductionPruning name key world error value nameEq keyEq finalR (reducedFinal closedR) (cumulativeEndpoint closedR)
    pruningR = nativeReductionPruning nameEq keyEq protocol right premisesR closedR

    0 episodes : NativeEpisodeInputs protocol inputs
    episodes = MkNativeEpisodeInputs (chainReplayCapital premisesL) (chainReplayCapital premisesR) uniqueL uniqueR paired

    0 exact : L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs))
      (projectEffectState @{nameEq} finalL) (projectEffectState @{nameEq} finalR)
    exact = nativeOriginalProjectedCut inputs episodes

||| The strict-A9 specialization retains the original reached-endpoint API.
export
0 nativeTheorem73Part2Pruned :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (0 alignedL : AlignedTransitions name key world error value nameEq keyEq left) ->
  (0 alignedR : AlignedTransitions name key world error value nameEq keyEq right) ->
  (0 disciplineL : RegistrationDiscipline protocol nameEq left) ->
  (0 disciplineR : RegistrationDiscipline protocol nameEq right) ->
  (0 wf : registryWellFormed @{nameEq} @{keyEq} initial = True) ->
  (0 empty : bindings (registry initial) = []) ->
  (0 quietL : quiet @{nameEq} @{keyEq} finalL = True) ->
  (0 quietR : quiet @{nameEq} @{keyEq} finalR = True) ->
  (0 noFailureL : noFailedFibers finalL = True) ->
  (0 noFailureR : noFailedFibers finalR = True) ->
  (0 totalL : TraceComponentsTotal nameEq keyEq left) ->
  (0 totalR : TraceComponentsTotal nameEq keyEq right) ->
  (0 independentL : TraceIndependent name key world error value keyEq left) ->
  (0 independentR : TraceIndependent name key world error value keyEq right) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right
    (generatedGenerationBijection inputs)) ->
  let rho = currentNameBijection (endpointRenaming inputs)
      closedL = deleteAllClosingEpisodesSpike nameEq keyEq protocol left
        (MkCanonicalizationPremises (nativeReplayFromTrace nameEq keyEq protocol left
          alignedL disciplineL wf empty quietL noFailureL totalL independentL))
      closedR = deleteAllClosingEpisodesSpike nameEq keyEq protocol right
        (MkCanonicalizationPremises (nativeReplayFromTrace nameEq keyEq protocol right
          alignedR disciplineR wf empty quietR noFailureR totalR independentR))
  in (L3R64MappedProjectedCut rho (projectEffectState @{nameEq} finalL) (projectEffectState @{nameEq} finalR),
      SystemEquivalentByRenaming name key world error value nameEq keyEq rho (reducedFinal closedL) (reducedFinal closedR),
      NativeReductionPruning name key world error value nameEq keyEq finalL (reducedFinal closedL) (cumulativeEndpoint closedL),
      NativeReductionPruning name key world error value nameEq keyEq finalR (reducedFinal closedR) (cumulativeEndpoint closedR))
nativeTheorem73Part2Pruned nameEq keyEq protocol left right alignedL alignedR disciplineL disciplineR
    wf empty quietL quietR noFailureL noFailureR totalL totalR independentL independentR inputs uniqueL uniqueR matched =
  nativeTheorem73Part2PrunedPaired nameEq keyEq protocol left right alignedL alignedR disciplineL disciplineR
    wf empty quietL quietR noFailureL noFailureR totalL totalR independentL independentR inputs uniqueL uniqueR
    (generatedOrchestrationForgetOrder matched)

||| Transport the reduced comparison back to the actual Lemma-57 prunings
||| of the originals. The original effect cut supplies the coeffect observation.
0 nativeObservePrunedOriginals :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (rho : NameBijection name) ->
  {0 finalL, finalR, reachedL, reachedR : SystemState name key value world error} ->
  (0 endpointL : CanonicalEndpointRelation name key world error value nameEq keyEq finalL reachedL) ->
  (0 endpointR : CanonicalEndpointRelation name key world error value nameEq keyEq finalR reachedR) ->
  (0 pruningL : NativeReductionPruning name key world error value nameEq keyEq finalL reachedL endpointL) ->
  (0 pruningR : NativeReductionPruning name key world error value nameEq keyEq finalR reachedR endpointR) ->
  (0 reduced : SystemEquivalentByRenaming name key world error value nameEq keyEq rho reachedL reachedR) ->
  (0 exact : L3R64MappedProjectedCut rho (projectEffectState @{nameEq} finalL)
    (projectEffectState @{nameEq} finalR)) ->
  SystemEquivalentByRenaming name key world error value nameEq keyEq rho
    (MkSystemState (worldState finalL) (prunedRegistry (reductionPruned pruningL)))
    (MkSystemState (worldState finalR) (prunedRegistry (reductionPruned pruningR)))
nativeObservePrunedOriginals {name} {key} {world} {error} {value} nameEq keyEq rho
    endpointL endpointR pruningL pruningR reduced exact =
  nativeConfluenceObserved nameEq keyEq rho exact (toPruned endpointL pruningL) (toPruned endpointR pruningR)
    (\actor => nativeControlTransport rho (reductionPrunedControls pruningL actor)
      (renamedControls reduced actor)
      (fiberControlMaybeSymmetric (reductionPrunedControls pruningR (renameForward rho actor))))
  where
    0 toPruned :
      {0 original, reached : SystemState name key value world error} ->
      (0 endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq original reached) ->
      (0 pruning : NativeReductionPruning name key world error value nameEq keyEq original reached endpoint) ->
      EffectStateRelated keyEq (projectEffectState @{nameEq} original)
        (projectEffectState {error} @{nameEq} (MkSystemState (worldState original) (prunedRegistry (reductionPruned pruning))))
    toPruned endpoint pruning = MkEffectStateRelated Refl
      (\actor => trans (tablesExact (endpointEffectsEquivalent endpoint) actor)
        (tablesExact (effectsEquivalent (nativeBridgeToPruning endpoint pruning)) actor))

||| Native Thm. 73(2) on the actual Lemma-57 leaf-pruned originals.
||| The certificates start at the original registries and prune exactly the
||| reduction's current withdrawal lists. At the single accepted Lemma-56
||| bijection, ≃ holds on the certified pruned states, and ≈ (ambient and
||| ordered tables) holds on the originals. No canonical schedule or order
||| on the generated-control pairs is needed (lines 2306–2307, 2354–2363).
export
0 nativeTheorem73Part2LeafPrunedOriginals :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (0 alignedL : AlignedTransitions name key world error value nameEq keyEq left) ->
  (0 alignedR : AlignedTransitions name key world error value nameEq keyEq right) ->
  (0 disciplineL : RegistrationDiscipline protocol nameEq left) ->
  (0 disciplineR : RegistrationDiscipline protocol nameEq right) ->
  (0 wf : registryWellFormed @{nameEq} @{keyEq} initial = True) ->
  (0 empty : bindings (registry initial) = []) ->
  (0 quietL : quiet @{nameEq} @{keyEq} finalL = True) ->
  (0 quietR : quiet @{nameEq} @{keyEq} finalR = True) ->
  (0 noFailureL : noFailedFibers finalL = True) ->
  (0 noFailureR : noFailedFibers finalR = True) ->
  (0 totalL : TraceComponentsTotal nameEq keyEq left) ->
  (0 totalR : TraceComponentsTotal nameEq keyEq right) ->
  (0 independentL : TraceIndependent name key world error value keyEq left) ->
  (0 independentR : TraceIndependent name key world error value keyEq right) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 paired : GeneratedOrchestrationPaired name key world error value nameEq left right
    (generatedGenerationBijection inputs)) ->
  let rho = currentNameBijection (endpointRenaming inputs)
      withdrawnL = endpointWithdrawnNames (cumulativeEndpoint (deleteAllClosingEpisodesSpike nameEq keyEq protocol left
        (MkCanonicalizationPremises (nativeReplayFromTrace nameEq keyEq protocol left
          alignedL disciplineL wf empty quietL noFailureL totalL independentL))))
      withdrawnR = endpointWithdrawnNames (cumulativeEndpoint (deleteAllClosingEpisodesSpike nameEq keyEq protocol right
        (MkCanonicalizationPremises (nativeReplayFromTrace nameEq keyEq protocol right
          alignedR disciplineR wf empty quietR noFailureR totalR independentR))))
  in (pruningL : PrunedRegistry name key world error value nameEq withdrawnL withdrawnL (registry finalL) **
      pruningR : PrunedRegistry name key world error value nameEq withdrawnR withdrawnR (registry finalR) **
      (SystemEquivalentByRenaming name key world error value nameEq keyEq rho
        (MkSystemState (worldState finalL) (prunedRegistry pruningL))
        (MkSystemState (worldState finalR) (prunedRegistry pruningR)),
       L3R64MappedProjectedCut rho (projectEffectState @{nameEq} finalL) (projectEffectState @{nameEq} finalR)))
nativeTheorem73Part2LeafPrunedOriginals nameEq keyEq protocol
    left right alignedL alignedR disciplineL disciplineR wf empty quietL quietR noFailureL noFailureR
    totalL totalR independentL independentR inputs uniqueL uniqueR paired =
  case nativeTheorem73Part2PrunedPaired nameEq keyEq protocol left right alignedL alignedR disciplineL disciplineR
    wf empty quietL quietR noFailureL noFailureR totalL totalR independentL independentR inputs uniqueL uniqueR paired of
    (exact, reduced, pruningL, pruningR) =>
      (reductionPruned pruningL ** reductionPruned pruningR **
        (nativeObservePrunedOriginals nameEq keyEq (currentNameBijection (endpointRenaming inputs))
          _ _ pruningL pruningR reduced exact, exact))

||| The original strict-A9 theorem is a specialization at the same map.
export
0 nativeTheorem73Part2LeafPrunedOriginalsStrict :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (0 alignedL : AlignedTransitions name key world error value nameEq keyEq left) ->
  (0 alignedR : AlignedTransitions name key world error value nameEq keyEq right) ->
  (0 disciplineL : RegistrationDiscipline protocol nameEq left) ->
  (0 disciplineR : RegistrationDiscipline protocol nameEq right) ->
  (0 wf : registryWellFormed @{nameEq} @{keyEq} initial = True) ->
  (0 empty : bindings (registry initial) = []) ->
  (0 quietL : quiet @{nameEq} @{keyEq} finalL = True) ->
  (0 quietR : quiet @{nameEq} @{keyEq} finalR = True) ->
  (0 noFailureL : noFailedFibers finalL = True) ->
  (0 noFailureR : noFailedFibers finalR = True) ->
  (0 totalL : TraceComponentsTotal nameEq keyEq left) ->
  (0 totalR : TraceComponentsTotal nameEq keyEq right) ->
  (0 independentL : TraceIndependent name key world error value keyEq left) ->
  (0 independentR : TraceIndependent name key world error value keyEq right) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right
    (generatedGenerationBijection inputs)) ->
  let rho = currentNameBijection (endpointRenaming inputs)
      withdrawnL = endpointWithdrawnNames (cumulativeEndpoint (deleteAllClosingEpisodesSpike nameEq keyEq protocol left
        (MkCanonicalizationPremises (nativeReplayFromTrace nameEq keyEq protocol left
          alignedL disciplineL wf empty quietL noFailureL totalL independentL))))
      withdrawnR = endpointWithdrawnNames (cumulativeEndpoint (deleteAllClosingEpisodesSpike nameEq keyEq protocol right
        (MkCanonicalizationPremises (nativeReplayFromTrace nameEq keyEq protocol right
          alignedR disciplineR wf empty quietR noFailureR totalR independentR))))
  in (pruningL : PrunedRegistry name key world error value nameEq withdrawnL withdrawnL (registry finalL) **
      pruningR : PrunedRegistry name key world error value nameEq withdrawnR withdrawnR (registry finalR) **
      (SystemEquivalentByRenaming name key world error value nameEq keyEq rho
        (MkSystemState (worldState finalL) (prunedRegistry pruningL))
        (MkSystemState (worldState finalR) (prunedRegistry pruningR)),
       L3R64MappedProjectedCut rho (projectEffectState @{nameEq} finalL) (projectEffectState @{nameEq} finalR)))
nativeTheorem73Part2LeafPrunedOriginalsStrict nameEq keyEq protocol
    left right alignedL alignedR disciplineL disciplineR wf empty quietL quietR noFailureL noFailureR
    totalL totalR independentL independentR inputs uniqueL uniqueR matched =
  nativeTheorem73Part2LeafPrunedOriginals nameEq keyEq protocol left right alignedL alignedR disciplineL disciplineR
    wf empty quietL quietR noFailureL noFailureR totalL totalR independentL independentR inputs uniqueL uniqueR
    (generatedOrchestrationForgetOrder matched)
