module DGamma.CP5ReachedPart1Endpoints

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP3Support
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5ExactPart1Endpoints
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5ReachedPruning
import DGamma.CP5Theorem73Reached
import DGamma.CP5VestigialPruning
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

0 lookupThroughBindings :
  {key : Type} -> {value : key -> Type} -> (ke : DecEq key) -> (k : key) ->
  (old, next : CoeffectContext key value) -> bindings old = bindings next ->
  lookupBinding @{ke} k old = lookupBinding @{ke} k next
lookupThroughBindings ke k (MkCoeffectContext old _) (MkCoeffectContext next _) exact = cong (lookupEntries @{ke} k) exact

||| Right-reference dual of canonicalCutThenRenamed. The accepted map is
||| oriented left-to-right throughout; postcomposition is in its codomain.
0 renamedThenCanonicalCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (raw : NameBijection name) ->
  {l, m, r : SystemState name key value world error} ->
  SystemEquivalentByRenaming name key world error value ne ke raw l m ->
  SystemEquivalent name key world error value ne ke m r ->
  SystemEquivalentByRenaming name key world error value ne ke raw l r
renamedThenCanonicalCut ne ke raw {m} {r} renamed same = MkSystemEquivalentByRenaming
  (trans (renamedAmbient renamed) (ambientExact (effectsEquivalent same)))
  (\a, k => trans (renamedTables renamed a k)
    (lookupThroughBindings ke k (effectTables (projectEffectState @{ne} m) (renameForward raw a))
      (effectTables (projectEffectState @{ne} r) (renameForward raw a)) (tablesExact (effectsEquivalent same) (renameForward raw a))))
  (\a => fiberRenamedMaybeThenControlSpike raw (renamedControls renamed a)
    (controlPointwise (controlsEquivalent same) (renameForward raw a)))

||| The selected tape uses the right original's literal namespace. Its
||| right observation needs no name transport, and its left observation
||| uses exactly the accepted map from the original confluence theorem.
public export
record ReachedRightBilateralEndpoint
  {name, key, world, error : Type} {value : key -> Type} {ne : DecEq name} {ke : DecEq key}
  {initial, finalL, finalR : SystemState name key value world error}
  {left : Transitions initial finalL} {right : Transitions initial finalR}
  (inputs : SameOrchestrationModuloGenerated ne ke left right) (selected : SystemState name key value world error) where
  constructor MkReachedRightBilateralEndpoint
  0 reachedSelectedPruningL : PrunedRegistry name key world error value ne (closingNames (leftFinalIndex (generatedRegistrationTree inputs)))
    (closingNames (leftFinalIndex (generatedRegistrationTree inputs))) (registry finalL)
  0 reachedSelectedPruningR : PrunedRegistry name key world error value ne (closingNames (rightFinalIndex (generatedRegistrationTree inputs)))
    (closingNames (rightFinalIndex (generatedRegistrationTree inputs))) (registry finalR)
  0 reachedSelectedPrunedL : SystemEquivalentByRenaming name key world error value ne ke (currentNameBijection (endpointRenaming inputs))
    (MkSystemState (worldState finalL) (prunedRegistry reachedSelectedPruningL)) selected
  0 reachedSelectedPrunedR : SystemEquivalent name key world error value ne ke
    (MkSystemState (worldState finalR) (prunedRegistry reachedSelectedPruningR)) selected
  0 reachedSelectedOriginalL : L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs))
    (projectEffectState @{ne} finalL) (projectEffectState @{ne} selected)
  0 reachedSelectedOriginalR : EffectStateRelated ke (projectEffectState @{ne} finalR) (projectEffectState @{ne} selected)

||| Right-reference companion to exactBilateralThroughSeed. Both use the
||| same identity seed comparison and the very same certified leaf chains.
export
0 reachedBilateralThroughRightSeed :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, finalL, finalR, seed, selected : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> ReachedConfluenceResult inputs ->
  (projection : CanonicalEndpointRelation name key world error value ne ke finalR seed) ->
  endpointWithdrawnNames projection = closingNames (rightFinalIndex (generatedRegistrationTree inputs)) ->
  SystemEquivalent name key world error value ne ke seed selected -> ReachedRightBilateralEndpoint inputs selected
reachedBilateralThroughRightSeed {name} {key} {world} {error} {value} {ne} {ke} {finalR} {selected}
    inputs (pruneL ** pruneR ** (confluent, exact)) projection scope seedToSelected =
  MkReachedRightBilateralEndpoint pruneL pruneR
    (renamedThenCanonicalCut ne ke (currentNameBijection (endpointRenaming inputs)) confluent
      (systemEquivalentTransitive (prunedSeedEquivalent projection pruneR scope) seedToSelected))
    (systemEquivalentTransitive (prunedSeedEquivalent projection pruneR scope) seedToSelected)
    (MkL3R64MappedProjectedCut (trans (cutAmbient exact) (ambientExact rightEffects))
      (\actor => trans (cutRows exact actor) (tablesExact rightEffects (renameForward (currentNameBijection (endpointRenaming inputs)) actor))))
    rightEffects
  where
    0 rightEffects : EffectStateRelated ke (projectEffectState @{ne} finalR) (projectEffectState @{ne} selected)
    rightEffects = effectStateRelatedTransitive (endpointEffectsEquivalent projection) (effectsEquivalent seedToSelected)
