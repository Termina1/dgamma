module DGamma.CP5NativeConfluence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5NativeCanonicalDomain
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5NativeEpisodeProjectedAlignment
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native Theorem 73(2) (2306–2307, proof 2351–2365). The supplied schedules
||| use guard-preserving placement; the comparison is of their *canonical*
||| endpoints. Their original capital includes the existing exact native
||| `TraceIndependent`. One Lemma 56 map witnesses endpoint ≃ (via full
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
nativeTheorem73Part2 {key} {value} nameEq keyEq protocol left right inputs capitalL capitalR uniqueL uniqueR matched =
  case nativeCanonicalProjectedCut inputs matched uniqueL uniqueR capitalL capitalR of
    exact => (currentNameBijection (endpointRenaming inputs) **
      (MkSystemEquivalentByRenaming (cutAmbient exact)
        (\actor, wanted => readLookup wanted
          (effectTables (projectEffectState @{nameEq} (canonicalFinal (canonicalSchedule capitalL))) actor)
          (effectTables (projectEffectState @{nameEq} (canonicalFinal (canonicalSchedule capitalR)))
            (renameForward (currentNameBijection (endpointRenaming inputs)) actor))
          (cutRows exact actor))
        (nativeCanonicalControls inputs
          (MkNativeEpisodeInputs (chainReplayCapital (capitalPremises capitalL))
            (chainReplayCapital (capitalPremises capitalR)) uniqueL uniqueR matched)
          capitalL capitalR), exact))
  where
    0 readLookup : (wanted : key) -> (a, b : CoeffectContext key value) -> bindings a = bindings b ->
      lookupBinding @{keyEq} wanted a = lookupBinding @{keyEq} wanted b
    readLookup wanted (MkCoeffectContext entries _) (MkCoeffectContext others _) rows =
      cong (lookupEntries @{keyEq} wanted) rows
