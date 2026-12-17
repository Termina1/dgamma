module DGamma.CP5Theorem73Exact

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ExactActivePrograms
import DGamma.CP5ExactRetainedAccumulator
import DGamma.CP5ExactEndpointEffects
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactPhysicalInventory
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactQuietControls
import DGamma.CP5GuardLegalIndependent
import DGamma.CP5L3R47OrdinaryAccumulatorField
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5ReachedPruneInputs
import DGamma.CP5Theorem73Reached
import DGamma.Effects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

0 exactPruneFromInventories :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> ExactSupportInputs protocol inputs ->
  {sl, sr : name -> Type} -> {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (ml : ExactPhysicalRealization ne ke left sl el) -> (mr : ExactPhysicalRealization ne ke right sr er) ->
  ExactPhysicalObservation ml -> ExactPhysicalObservation mr ->
  ExactIteratorPairwise name gamma sl el -> ExactIteratorPairwise name gamma sr er ->
  {wl : List (L3R61Forward left)} -> {wr : List (L3R61Forward right)} ->
  L3R62Inventory ne ke left left wl -> L3R62Inventory ne ke right right wr ->
  GuardLegalCut ne ke left finalL -> GuardLegalCut ne ke right finalR -> ReachedPruneInputs protocol inputs
exactPruneFromInventories inputs cap ml mr obsL obsR lawsL lawsR invL invR reachedL reachedR =
  MkReachedPruneInputs
    (MkReachedPruneData (exactAlignedL cap) (exactDisciplineL cap) (exactStartWellFormed cap) (exactStartEmpty cap)
      (exactEndQuietL cap) (exactNoFailureL cap) (exactProvisionL cap) (exactUniqueL cap)
      (exactUninstalledRow ml obsL lawsL (exactStartEmpty cap) reachedL invL))
    (MkReachedPruneData (exactAlignedR cap) (exactDisciplineR cap) (exactStartWellFormed cap) (exactStartEmpty cap)
      (exactEndQuietR cap) (exactNoFailureR cap) (exactProvisionR cap) (exactUniqueR cap)
      (exactUninstalledRow mr obsR lawsR (exactStartEmpty cap) reachedR invR)) (exactA9 cap)

0 exactAccumulatorFromInventories :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> ExactSupportInputs protocol inputs ->
  {sl, sr : name -> Type} -> {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (ml : ExactPhysicalRealization ne ke left sl el) -> (mr : ExactPhysicalRealization ne ke right sr er) ->
  ExactIteratorPairwise name gamma sl el -> ExactIteratorPairwise name gamma sr er ->
  ExactCursorCompatible (currentNameBijection (endpointRenaming inputs)) ml mr ->
  ExactPairedUndo (currentNameBijection (endpointRenaming inputs)) ml mr ->
  encodePhysical ml initial = encodePhysical mr initial ->
  {wl : List (L3R61Forward left)} -> {wr : List (L3R61Forward right)} ->
  L3R62Inventory ne ke left left wl -> L3R62Inventory ne ke right right wr ->
  ReachedAccumulatorPair ne (currentNameBijection (endpointRenaming inputs)) finalL finalR
exactAccumulatorFromInventories inputs cap ml mr lawsL lawsR forward inverse origin invL invR actor
    (MkFiber component parentL bitL tableL lifecycleL) (MkFiber _ parentR bitR tableR lifecycleR) foundL foundR Refl =
  \undoL, undoR, viewL, viewR, activeL, activeR => case activeL of
    Refl => case activeR of
      Refl => exactRetainedAccumulator (currentNameBijection (endpointRenaming inputs)) ml mr lawsL lawsR forward inverse origin
        (exactStartEmpty cap) (exactAlignedL cap) (exactAlignedR cap) invL invR actor foundL foundR

||| Repaired native Theorem 73(2) with order-free A9 and exact Def.19.
||| The native callbacks obey exact local recovery. Their paper interpretation
||| reads single physical operations and the inverse of each actual captured
||| cursor (at the input of the stored function, not a rescheduled origin).
||| Both observations use one Lemma-56 map; ≃ is on the actual Lemma-57 leaf
||| prunings and ≈ is exact on the original ambient and ordered owned rows.
export
0 theorem73ConfluenceOrderFreeExact :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) -> {protocol : RegistrationProtocol key value world error} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> ExactSupportInputs protocol inputs ->
  {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (ml : ExactPhysicalRealization ne ke left sl el) -> (mr : ExactPhysicalRealization ne ke right sr er) ->
  (obsL : ExactPhysicalObservation ml) -> (obsR : ExactPhysicalObservation mr) ->
  ExactIteratorPairwise name gamma sl el -> ExactIteratorPairwise name gamma sr er ->
  ExactCursorCompatible (currentNameBijection (endpointRenaming inputs)) ml mr ->
  ExactPairedUndo (currentNameBijection (endpointRenaming inputs)) ml mr ->
  encodePhysical ml initial = encodePhysical mr initial ->
  ((g : gamma) -> L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs)) (observePhysical obsL g) (observePhysical obsR g)) ->
  ReachedConfluenceResult inputs
theorem73ConfluenceOrderFreeExact {ne} {ke} left right inputs cap ml mr obsL obsR lawsL lawsR forward inverse origin coordinates =
  case exactOriginalInventory ne ke left (exactStartEmpty cap) (exactAlignedL cap) ml obsL lawsL of
    (_ ** (invL, reachedL)) => case exactOriginalInventory ne ke right (exactStartEmpty cap) (exactAlignedR cap) mr obsR lawsR of
      (_ ** (invR, reachedR)) =>
        let 0 pruning = exactPruneFromInventories inputs cap ml mr obsL obsR lawsL lawsR invL invR reachedL reachedR in
          reachedConfluenceWith inputs pruning
            (exactQuietOrdinaryControls inputs pruning
              (exactAccumulatorFromInventories inputs cap ml mr lawsL lawsR forward inverse origin invL invR))
            (theorem73ExactOriginalEffects left right inputs cap ml mr obsL obsR lawsL lawsR forward origin coordinates)
