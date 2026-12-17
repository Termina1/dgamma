module DGamma.CP5ExactPart1Endpoints

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP3Support
import DGamma.CP5CanonicalEpisodeAlgebra
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5NativeCandidateEndpoint
import DGamma.CP5O20EndpointRebaseBoundarySpike
import DGamma.CP5ReachedPruning
import DGamma.CP5Theorem73Reached
import DGamma.CP5VestigialPruning
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The source/deletion obligation is about the checked seed, never about
||| the eventual winner. Read the resulting same-name equivalence on any
||| certified Lemma-57 leaf chain for exactly that withdrawal list.
export
0 prunedSeedEquivalent :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {original, seed : SystemState name key value world error} -> {scope : List name} ->
  (projection : CanonicalEndpointRelation name key world error value ne ke original seed) ->
  (prune : PrunedRegistry name key world error value ne scope scope (registry original)) ->
  endpointWithdrawnNames projection = scope ->
  SystemEquivalent name key world error value ne ke (MkSystemState (worldState original) (prunedRegistry prune)) seed
prunedSeedEquivalent {name} {key} {world} {error} {value} {ne} {ke} {original} {seed} projection prune Refl =
  MkSystemEquivalent (MkEffectStateRelated (ambientExact (endpointEffectsEquivalent projection))
    (\actor => trans (sym (nativePrunedRows projection prune actor)) (tablesExact (endpointEffectsEquivalent projection) actor)))
    (MkControlEquivalent controls)
  where
    0 missing : (actor : name) -> Elem actor (endpointWithdrawnNames projection) ->
      lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry seed) = Nothing
    missing actor member = case endpointNamesWithdrawn projection actor member of
      NameAlreadyAbsent _ gone => gone
      VestigialNameWithdrawn _ _ _ _ _ gone => gone

    0 controls : (actor : name) -> FiberControlMaybeRelated {name} {key} {world} {error} {value}
      (lookupFiber @{ne} actor (prunedRegistry prune)) (lookupFiber @{ne} actor (registry seed))
    controls actor = case isElem @{ne} actor (endpointWithdrawnNames projection) of
      Yes member => rewrite prunedMissing prune actor member in rewrite missing actor member in NoControlFibers
      No kept => rewrite pruningLookupOutside (pruningSteps prune) actor kept in endpointControlsOutside projection actor kept

||| Part (1) observations on one selected state, in the left reference
||| namespace. The right comparison reads from the selection toward the
||| other source to use exactly the Part (2) map, not a new bijection.
public export
record ExactBilateralEndpoint
  {name, key, world, error : Type} {value : key -> Type} {ne : DecEq name} {ke : DecEq key}
  {initial, finalL, finalR : SystemState name key value world error}
  {left : Transitions initial finalL} {right : Transitions initial finalR}
  (inputs : SameOrchestrationModuloGenerated ne ke left right) (selected : SystemState name key value world error) where
  constructor MkExactBilateralEndpoint
  0 selectedPruneL : PrunedRegistry name key world error value ne (closingNames (leftFinalIndex (generatedRegistrationTree inputs)))
    (closingNames (leftFinalIndex (generatedRegistrationTree inputs))) (registry finalL)
  0 selectedPruneR : PrunedRegistry name key world error value ne (closingNames (rightFinalIndex (generatedRegistrationTree inputs)))
    (closingNames (rightFinalIndex (generatedRegistrationTree inputs))) (registry finalR)
  0 selectedPrunedControlsL : SystemEquivalentByRenaming name key world error value ne ke identityNameBijection
    (MkSystemState (worldState finalL) (prunedRegistry selectedPruneL)) selected
  0 selectedPrunedControlsR : SystemEquivalentByRenaming name key world error value ne ke (currentNameBijection (endpointRenaming inputs))
    selected (MkSystemState (worldState finalR) (prunedRegistry selectedPruneR))
  0 selectedOriginalEffectsL : EffectStateRelated ke (projectEffectState @{ne} finalL) (projectEffectState @{ne} selected)
  0 selectedOriginalEffectsR : L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs))
    (projectEffectState @{ne} selected) (projectEffectState @{ne} finalR)

||| Compose the seed deletion and selected comparisons, then transport
||| to the other original using the very prunings from Part (2).
export
0 exactBilateralThroughSeed :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, finalL, finalR, seed, selected : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> ReachedConfluenceResult inputs ->
  (projection : CanonicalEndpointRelation name key world error value ne ke finalL seed) ->
  endpointWithdrawnNames projection = closingNames (leftFinalIndex (generatedRegistrationTree inputs)) ->
  SystemEquivalent name key world error value ne ke seed selected -> ExactBilateralEndpoint inputs selected
exactBilateralThroughSeed {name} {key} {world} {error} {value} {ne} {ke} {finalL} {finalR} {seed} {selected}
    inputs (pruneL ** pruneR ** (confluent, exact)) projection scope seedToSelected =
  MkExactBilateralEndpoint pruneL pruneR
    (canonicalCutThenRenamed ne ke identityNameBijection prunedToSelected
      (MkSystemEquivalentByRenaming Refl (\_, _ => Refl)
        (\actor => o20IdentityMaybeFiber (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry selected)))))
    (canonicalCutThenRenamed ne ke (currentNameBijection (endpointRenaming inputs))
      (systemEquivalentSymmetric prunedToSelected) confluent)
    originalEffects
    (MkL3R64MappedProjectedCut (trans (sym (ambientExact originalEffects)) (cutAmbient exact))
      (\actor => trans (sym (tablesExact originalEffects actor)) (cutRows exact actor)))
  where
    0 prunedToSelected : SystemEquivalent name key world error value ne ke
      (MkSystemState (worldState finalL) (prunedRegistry pruneL)) selected
    prunedToSelected = systemEquivalentTransitive (prunedSeedEquivalent projection pruneL scope) seedToSelected

    0 originalEffects : EffectStateRelated ke (projectEffectState @{ne} finalL) (projectEffectState @{ne} selected)
    originalEffects = effectStateRelatedTransitive (endpointEffectsEquivalent projection) (effectsEquivalent seedToSelected)
