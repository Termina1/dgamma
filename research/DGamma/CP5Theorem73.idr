module DGamma.CP5Theorem73

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5NativeConfluence
import DGamma.CP5NativeReplayFromTrace
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5VestigialPruning
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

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
