module DGamma.CP5Theorem73

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalIndependentMinimum
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalReverseInputs
import DGamma.CP5CanonicalStableRenaming
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5NativeChosenRoster
import DGamma.CP5NativeConfluence
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5NativeReplayFromTrace
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5VestigialPruning
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Repaired native Theorem 73(1) (lines 2302–2305, 2333–2350), with
||| exactly the raw trace, freshness, and order-free A9 premises of
||| `theorem73ConfluenceOrderFree`. The two tapes share one selected native
||| execution in the right-hand reference namespace. Root order and native
||| guards replace an unconditional root-first, contiguous episode order.
||| `checkedSelection` certifies the support-rank/ID least licensed word
||| over the full occurrence roster (or the empty tape); `selectedCapital`
||| and `selectedClosingFree` certify the same checked execution.
||| Both observations are on that execution's endpoint: exact original
||| ambient and ordered coeffect tables, and renamed control and coeffect
||| lookups on each original's certified Lemma-57 leaf pruning.
export
0 theorem73CanonicalFormOrderFree :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {gamma0, gammaTL, gammaTR : SystemState name key value world error} ->
  (stepsL : Transitions gamma0 gammaTL) -> (stepsR : Transitions gamma0 gammaTR) ->
  (0 alignedL : AlignedTransitions name key world error value nameEq keyEq stepsL) ->
  (0 alignedR : AlignedTransitions name key world error value nameEq keyEq stepsR) ->
  (0 rankedRegistrationsL : RegistrationDiscipline protocol nameEq stepsL) ->
  (0 rankedRegistrationsR : RegistrationDiscipline protocol nameEq stepsR) ->
  (0 wellFormed0 : registryWellFormed @{nameEq} @{keyEq} gamma0 = True) ->
  (0 empty0 : bindings (registry gamma0) = []) ->
  (0 quietL : quiet @{nameEq} @{keyEq} gammaTL = True) ->
  (0 quietR : quiet @{nameEq} @{keyEq} gammaTR = True) ->
  (0 noFailureL : noFailedFibers gammaTL = True) ->
  (0 noFailureR : noFailedFibers gammaTR = True) ->
  (0 totalOnProvisionL : TraceComponentsTotal nameEq keyEq stepsL) ->
  (0 totalOnProvisionR : TraceComponentsTotal nameEq keyEq stepsR) ->
  (0 pairwiseIndependentL : TraceIndependent name key world error value keyEq stepsL) ->
  (0 pairwiseIndependentR : TraceIndependent name key world error value keyEq stepsR) ->
  (sameOrchestration : SameOrchestrationModuloGenerated nameEq keyEq stepsL stepsR) ->
  (0 rawFreshL : UniqueRawNameInsertions name key world error value nameEq keyEq stepsL) ->
  (0 rawFreshR : UniqueRawNameInsertions name key world error value nameEq keyEq stepsR) ->
  (0 sameGeneratedControls : GeneratedOrchestrationPaired name key world error value nameEq stepsL stepsR
    (generatedGenerationBijection sameOrchestration)) ->
  let replayL = nativeReplayFromTrace nameEq keyEq protocol stepsL
        alignedL rankedRegistrationsL wellFormed0 empty0 quietL noFailureL totalOnProvisionL pairwiseIndependentL
      replayR = nativeReplayFromTrace nameEq keyEq protocol stepsR
        alignedR rankedRegistrationsR wellFormed0 empty0 quietR noFailureR totalOnProvisionR pairwiseIndependentR
  in (roster : CommonGuardRoster sameOrchestration **
      picked : NativeCommonCandidate nameEq keyEq protocol gamma0 (commonGuardSlots nameEq roster) **
      CommonCandidateEndpointAgreement sameOrchestration
        (deleteAllClosingEpisodesSpike nameEq keyEq protocol stepsL (MkCanonicalizationPremises replayL))
        (deleteAllClosingEpisodesSpike nameEq keyEq protocol stepsR (MkCanonicalizationPremises replayR))
        (certifiedFinal (checkedCommonExecution (checkedSelection picked))))
theorem73CanonicalFormOrderFree nameEq keyEq protocol {gamma0} stepsL stepsR alignedL alignedR
    rankedRegistrationsL rankedRegistrationsR wellFormed0 empty0 quietL quietR noFailureL noFailureR
    totalOnProvisionL totalOnProvisionR pairwiseIndependentL pairwiseIndependentR sameOrchestration
    rawFreshL rawFreshR sameGeneratedControls =
  nativeTheorem73Part1 nameEq keyEq protocol gamma0 stepsL stepsR sameOrchestration
    (MkNativeEpisodeInputs
      (nativeReplayFromTrace nameEq keyEq protocol stepsL alignedL rankedRegistrationsL wellFormed0 empty0
        quietL noFailureL totalOnProvisionL pairwiseIndependentL)
      (nativeReplayFromTrace nameEq keyEq protocol stepsR alignedR rankedRegistrationsR wellFormed0 empty0
        quietR noFailureR totalOnProvisionR pairwiseIndependentR)
      rawFreshL rawFreshR sameGeneratedControls)

||| Native Theorem 73(2) (lines 2301–2307), with the Lemma 72 withdrawals.
||| `stepsL/R` are rule sequences from `gamma0` (Defs. 47/53);
||| `alignedL/R` tie their guards to the chosen equality dictionaries.
||| `wellFormed0` and `empty0` give the Def. 58 invariant and Def. 53 origin;
||| `protocol` and `rankedRegistrationsL/R` supply the native rank discipline
||| for Def. 47 registrations and the well-foundedness used in Lemma 68.
||| `quietL/R` and `noFailureL/R` are the Def. 49/Thm. 73 endpoint premises;
||| `totalOnProvisionL/R` are Def. 69 and `pairwiseIndependentL/R` strengthen
||| Def. 60 to exact native effect commutation. Def. 67 support is derived.
||| `sameOrchestration` and `sameGeneratedControls` interpret "same
||| orchestration steps" with birth and strict generated-control matching (A9);
||| `rawFreshL/R` make the native raw-name correspondence persistent.
||| The same Lemma 56 `chi` gives Def. 53 ≃ on the certified Lemma 57
||| leaf-pruned originals and exact native ≈ on the original effects.
export
0 theorem73Confluence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {gamma0, gammaTL, gammaTR : SystemState name key value world error} ->
  (stepsL : Transitions gamma0 gammaTL) -> (stepsR : Transitions gamma0 gammaTR) ->
  (0 alignedL : AlignedTransitions name key world error value nameEq keyEq stepsL) ->
  (0 alignedR : AlignedTransitions name key world error value nameEq keyEq stepsR) ->
  (0 rankedRegistrationsL : RegistrationDiscipline protocol nameEq stepsL) ->
  (0 rankedRegistrationsR : RegistrationDiscipline protocol nameEq stepsR) ->
  (0 wellFormed0 : registryWellFormed @{nameEq} @{keyEq} gamma0 = True) ->
  (0 empty0 : bindings (registry gamma0) = []) ->
  (0 quietL : quiet @{nameEq} @{keyEq} gammaTL = True) ->
  (0 quietR : quiet @{nameEq} @{keyEq} gammaTR = True) ->
  (0 noFailureL : noFailedFibers gammaTL = True) ->
  (0 noFailureR : noFailedFibers gammaTR = True) ->
  (0 totalOnProvisionL : TraceComponentsTotal nameEq keyEq stepsL) ->
  (0 totalOnProvisionR : TraceComponentsTotal nameEq keyEq stepsR) ->
  (0 pairwiseIndependentL : TraceIndependent name key world error value keyEq stepsL) ->
  (0 pairwiseIndependentR : TraceIndependent name key world error value keyEq stepsR) ->
  (sameOrchestration : SameOrchestrationModuloGenerated nameEq keyEq stepsL stepsR) ->
  (0 rawFreshL : UniqueRawNameInsertions name key world error value nameEq keyEq stepsL) ->
  (0 rawFreshR : UniqueRawNameInsertions name key world error value nameEq keyEq stepsR) ->
  (0 sameGeneratedControls : GeneratedOrchestrationMatched name key world error value nameEq stepsL stepsR
    (generatedGenerationBijection sameOrchestration)) ->
  let chi = currentNameBijection (endpointRenaming sameOrchestration)
      withdrawnL = endpointWithdrawnNames (cumulativeEndpoint (deleteAllClosingEpisodesSpike nameEq keyEq protocol stepsL
        (MkCanonicalizationPremises (nativeReplayFromTrace nameEq keyEq protocol stepsL
          alignedL rankedRegistrationsL wellFormed0 empty0 quietL noFailureL totalOnProvisionL pairwiseIndependentL))))
      withdrawnR = endpointWithdrawnNames (cumulativeEndpoint (deleteAllClosingEpisodesSpike nameEq keyEq protocol stepsR
        (MkCanonicalizationPremises (nativeReplayFromTrace nameEq keyEq protocol stepsR
          alignedR rankedRegistrationsR wellFormed0 empty0 quietR noFailureR totalOnProvisionR pairwiseIndependentR))))
  in (pruningL : PrunedRegistry name key world error value nameEq withdrawnL withdrawnL (registry gammaTL) **
      pruningR : PrunedRegistry name key world error value nameEq withdrawnR withdrawnR (registry gammaTR) **
      (SystemEquivalentByRenaming name key world error value nameEq keyEq chi
        (MkSystemState (worldState gammaTL) (prunedRegistry pruningL))
        (MkSystemState (worldState gammaTR) (prunedRegistry pruningR)),
       L3R64MappedProjectedCut chi (projectEffectState @{nameEq} gammaTL) (projectEffectState @{nameEq} gammaTR)))
theorem73Confluence = CP5NativeConfluence.nativeTheorem73Part2LeafPrunedOriginalsStrict

||| Native Theorem 73(2) with order-free A9 (lines 2306–2307, 2354–2363).
||| Only generated-control chronology is relaxed: the same accepted generation
||| bijection matches kind and exact current birth, with multiplicity. Root
||| inputs, registration correspondence, and both endpoint observations are
||| as in `theorem73Confluence`.
export
0 theorem73ConfluenceOrderFree :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {gamma0, gammaTL, gammaTR : SystemState name key value world error} ->
  (stepsL : Transitions gamma0 gammaTL) -> (stepsR : Transitions gamma0 gammaTR) ->
  (0 alignedL : AlignedTransitions name key world error value nameEq keyEq stepsL) ->
  (0 alignedR : AlignedTransitions name key world error value nameEq keyEq stepsR) ->
  (0 rankedRegistrationsL : RegistrationDiscipline protocol nameEq stepsL) ->
  (0 rankedRegistrationsR : RegistrationDiscipline protocol nameEq stepsR) ->
  (0 wellFormed0 : registryWellFormed @{nameEq} @{keyEq} gamma0 = True) ->
  (0 empty0 : bindings (registry gamma0) = []) ->
  (0 quietL : quiet @{nameEq} @{keyEq} gammaTL = True) ->
  (0 quietR : quiet @{nameEq} @{keyEq} gammaTR = True) ->
  (0 noFailureL : noFailedFibers gammaTL = True) ->
  (0 noFailureR : noFailedFibers gammaTR = True) ->
  (0 totalOnProvisionL : TraceComponentsTotal nameEq keyEq stepsL) ->
  (0 totalOnProvisionR : TraceComponentsTotal nameEq keyEq stepsR) ->
  (0 pairwiseIndependentL : TraceIndependent name key world error value keyEq stepsL) ->
  (0 pairwiseIndependentR : TraceIndependent name key world error value keyEq stepsR) ->
  (sameOrchestration : SameOrchestrationModuloGenerated nameEq keyEq stepsL stepsR) ->
  (0 rawFreshL : UniqueRawNameInsertions name key world error value nameEq keyEq stepsL) ->
  (0 rawFreshR : UniqueRawNameInsertions name key world error value nameEq keyEq stepsR) ->
  (0 sameGeneratedControls : GeneratedOrchestrationPaired name key world error value nameEq stepsL stepsR
    (generatedGenerationBijection sameOrchestration)) ->
  let chi = currentNameBijection (endpointRenaming sameOrchestration)
      withdrawnL = endpointWithdrawnNames (cumulativeEndpoint (deleteAllClosingEpisodesSpike nameEq keyEq protocol stepsL
        (MkCanonicalizationPremises (nativeReplayFromTrace nameEq keyEq protocol stepsL
          alignedL rankedRegistrationsL wellFormed0 empty0 quietL noFailureL totalOnProvisionL pairwiseIndependentL))))
      withdrawnR = endpointWithdrawnNames (cumulativeEndpoint (deleteAllClosingEpisodesSpike nameEq keyEq protocol stepsR
        (MkCanonicalizationPremises (nativeReplayFromTrace nameEq keyEq protocol stepsR
          alignedR rankedRegistrationsR wellFormed0 empty0 quietR noFailureR totalOnProvisionR pairwiseIndependentR))))
  in (pruningL : PrunedRegistry name key world error value nameEq withdrawnL withdrawnL (registry gammaTL) **
      pruningR : PrunedRegistry name key world error value nameEq withdrawnR withdrawnR (registry gammaTR) **
      (SystemEquivalentByRenaming name key world error value nameEq keyEq chi
        (MkSystemState (worldState gammaTL) (prunedRegistry pruningL))
        (MkSystemState (worldState gammaTR) (prunedRegistry pruningR)),
       L3R64MappedProjectedCut chi (projectEffectState @{nameEq} gammaTL) (projectEffectState @{nameEq} gammaTR)))
theorem73ConfluenceOrderFree = CP5NativeConfluence.nativeTheorem73Part2LeafPrunedOriginals

||| One control from each reversed block suffices. For each selected left
||| control, its kind and mapped current generation pin the right ordinal;
||| uniqueness concerns physical positions, not equality of proof tokens.
|||
||| In R214/R220, literal external inputs fix the parent births of 4 and 0.
||| Their only generated births are children 5 and 1, respectively, so
||| parent-local birth matching cannot exchange the two child generations.
||| At zero-based action ordinals, child 5's (Retire, Remove) goes from
||| (4, 6) in AB to (12, 14) in BA; child 1's goes the other way. Either
||| control kind witnesses the inversion. Swapping the forced root names
||| 6 and 2 in the replay keeps the external input word fixed; it does not
||| undo this generated-control inversion under the accepted input map.
export
0 strictA9ExcludesReversedGeneratedBlocks :
  {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  {0 nameEq : DecEq name} ->
  {0 initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {0 left : Transitions initial leftFinal} -> {0 right : Transitions initial rightFinal} ->
  {0 renaming : RegistrationGenerationBijection name} ->
  (0 leftA, leftB : LocatedGeneratedOrchestration name key world error value nameEq left) ->
  (0 rightA, rightB : LocatedGeneratedOrchestration name key world error value nameEq right) ->
  (0 uniqueA : (candidate : LocatedGeneratedOrchestration name key world error value nameEq right) ->
    generatedRemoval candidate = generatedRemoval leftA ->
    generationForward renaming (generatedCurrent leftA) = generatedCurrent candidate ->
    locatedActionOrdinal (generatedOccurrence candidate) = locatedActionOrdinal (generatedOccurrence rightA)) ->
  (0 uniqueB : (candidate : LocatedGeneratedOrchestration name key world error value nameEq right) ->
    generatedRemoval candidate = generatedRemoval leftB ->
    generationForward renaming (generatedCurrent leftB) = generatedCurrent candidate ->
    locatedActionOrdinal (generatedOccurrence candidate) = locatedActionOrdinal (generatedOccurrence rightB)) ->
  (0 leftOrder : LT (locatedActionOrdinal (generatedOccurrence leftA))
    (locatedActionOrdinal (generatedOccurrence leftB))) ->
  (0 rightOrder : LT (locatedActionOrdinal (generatedOccurrence rightB))
    (locatedActionOrdinal (generatedOccurrence rightA))) ->
  (0 strict : GeneratedOrchestrationMatched name key world error value nameEq left right renaming) -> Void
strictA9ExcludesReversedGeneratedBlocks leftA leftB rightA rightB uniqueA uniqueB leftOrder rightOrder strict =
  LTEImpliesNotGT (lteSuccLeft forwardOrder) rightOrder
  where
    0 forwardOrder : LT (locatedActionOrdinal (generatedOccurrence rightA))
      (locatedActionOrdinal (generatedOccurrence rightB))
    forwardOrder =
      rewrite sym (uniqueA (generatedForward strict leftA)
        (generatedForwardKind strict leftA) (generatedForwardGeneration strict leftA)) in
      rewrite sym (uniqueB (generatedForward strict leftB)
        (generatedForwardKind strict leftB) (generatedForwardGeneration strict leftB)) in
      generatedOrderPreserved strict leftA leftB leftOrder

||| Repaired Theorem 73(1), lines 2302–2305 and 2333–2363: changing
||| which source is the reference of the actual phase-1 constructor does
||| not change its chosen native word, except for one Lemma-56 bijection.
||| Both sides build a full roster and run the complete native verifier;
||| no cell, catalogue, precedence, sorted schedule or endpoint equality
||| is an additional premise.
export
0 theorem73CanonicalFormOrderFreeDeterministic :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {gamma0, gammaTL, gammaTR : SystemState name key value world error} ->
  (stepsL : Transitions gamma0 gammaTL) -> (stepsR : Transitions gamma0 gammaTR) ->
  (0 alignedL : AlignedTransitions name key world error value nameEq keyEq stepsL) ->
  (0 alignedR : AlignedTransitions name key world error value nameEq keyEq stepsR) ->
  (0 rankedRegistrationsL : RegistrationDiscipline protocol nameEq stepsL) ->
  (0 rankedRegistrationsR : RegistrationDiscipline protocol nameEq stepsR) ->
  (0 wellFormed0 : registryWellFormed @{nameEq} @{keyEq} gamma0 = True) ->
  (0 empty0 : bindings (registry gamma0) = []) ->
  (0 quietL : quiet @{nameEq} @{keyEq} gammaTL = True) ->
  (0 quietR : quiet @{nameEq} @{keyEq} gammaTR = True) ->
  (0 noFailureL : noFailedFibers gammaTL = True) ->
  (0 noFailureR : noFailedFibers gammaTR = True) ->
  (0 totalOnProvisionL : TraceComponentsTotal nameEq keyEq stepsL) ->
  (0 totalOnProvisionR : TraceComponentsTotal nameEq keyEq stepsR) ->
  (0 pairwiseIndependentL : TraceIndependent name key world error value keyEq stepsL) ->
  (0 pairwiseIndependentR : TraceIndependent name key world error value keyEq stepsR) ->
  (sameOrchestration : SameOrchestrationModuloGenerated nameEq keyEq stepsL stepsR) ->
  (0 rawFreshL : UniqueRawNameInsertions name key world error value nameEq keyEq stepsL) ->
  (0 rawFreshR : UniqueRawNameInsertions name key world error value nameEq keyEq stepsR) ->
  (0 sameGeneratedControls : GeneratedOrchestrationPaired name key world error value nameEq stepsL stepsR
    (generatedGenerationBijection sameOrchestration)) ->
  let replayL = nativeReplayFromTrace nameEq keyEq protocol stepsL
        alignedL rankedRegistrationsL wellFormed0 empty0 quietL noFailureL totalOnProvisionL pairwiseIndependentL
      replayR = nativeReplayFromTrace nameEq keyEq protocol stepsR
        alignedR rankedRegistrationsR wellFormed0 empty0 quietR noFailureR totalOnProvisionR pairwiseIndependentR
      capital = MkNativeEpisodeInputs replayL replayR rawFreshL rawFreshR sameGeneratedControls
      leftForm = theorem73CanonicalFormOrderFree nameEq keyEq protocol stepsR stepsL alignedR alignedL
        rankedRegistrationsR rankedRegistrationsL wellFormed0 empty0 quietR quietL noFailureR noFailureL
        totalOnProvisionR totalOnProvisionL pairwiseIndependentR pairwiseIndependentL (reverseOrchestrationInputs sameOrchestration)
        rawFreshR rawFreshL (reverseGeneratedControls sameOrchestration sameGeneratedControls)
      rightForm = theorem73CanonicalFormOrderFree nameEq keyEq protocol stepsL stepsR alignedL alignedR
        rankedRegistrationsL rankedRegistrationsR wellFormed0 empty0 quietL quietR noFailureL noFailureR
        totalOnProvisionL totalOnProvisionR pairwiseIndependentL pairwiseIndependentR sameOrchestration rawFreshL rawFreshR sameGeneratedControls
  in (tapeMap : StableTapeRenaming sameOrchestration
        (retainedBirthChronologies (orchestrationSlots (commonGuardRoster nameEq keyEq protocol stepsL stepsR sameOrchestration capital))) **
    map (renamedGuardAction (tapeNameBijection tapeMap)) (normalizedNativeActions (fst (snd leftForm))) =
      normalizedNativeActions (fst (snd rightForm)))
theorem73CanonicalFormOrderFreeDeterministic nameEq keyEq protocol {gamma0} stepsL stepsR alignedL alignedR
    rankedRegistrationsL rankedRegistrationsR wellFormed0 empty0 quietL quietR noFailureL noFailureR
    totalOnProvisionL totalOnProvisionR pairwiseIndependentL pairwiseIndependentR sameOrchestration@(MkSameOrchestrationModuloGenerated _ _ _ _ _)
    rawFreshL rawFreshR sameGeneratedControls =
  nativeTheorem73Part1IndependentRosters nameEq keyEq protocol gamma0 stepsL stepsR sameOrchestration
    (MkNativeEpisodeInputs
      (nativeReplayFromTrace nameEq keyEq protocol stepsL alignedL rankedRegistrationsL wellFormed0 empty0
        quietL noFailureL totalOnProvisionL pairwiseIndependentL)
      (nativeReplayFromTrace nameEq keyEq protocol stepsR alignedR rankedRegistrationsR wellFormed0 empty0
        quietR noFailureR totalOnProvisionR pairwiseIndependentR)
      rawFreshL rawFreshR sameGeneratedControls)
