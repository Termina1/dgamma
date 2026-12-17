module DGamma.CP5ReachedOrdinaryControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R45OrdinaryQuietEquivalence
import DGamma.CP5L3R45OrdinaryQuietGap
import DGamma.CP5L3R45QuietLifeFields
import DGamma.CP5L3R47RenameView
import DGamma.CP5L3R47TargetViewAgreement
import DGamma.CP5L3R47ViewRelatedAtHits
import DGamma.CP5L3R47OrdinaryAccumulatorField
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5ReachedEndpointEffects
import DGamma.CP5ReachedEpisodeAlignment
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedProviders
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Supply the guarded accumulator relation for the two actual queried
||| cells. Compare the physical peer reading with the caller's right lookup.
0 reachedOriginalGuardedAccumulator :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  {protocol : RegistrationProtocol key value world error} -> ReachedEpisodeInputs protocol inputs ->
  (actor : name) -> (cellL, cellR : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry endL) = Just cellL ->
  lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
    (registry endR) = Just cellR ->
  (componentEq : fiberComponent cellL = fiberComponent cellR) ->
  L3R47OrdinaryAccumulatorField cellL cellR componentEq
reachedOriginalGuardedAccumulator {name} {key} {world} {error} {value} {nameEq} {endL} {endR} inputs cap actor
    (MkFiber component parentL bitL tableL lifeL) (MkFiber _ parentR bitR tableR lifeR) foundL foundR Refl =
  \undoL, undoR, viewL, viewR, activeL, activeR =>
    case activeL of
      Refl => case activeR of
        Refl => readPeer undoL undoR viewL viewR foundL foundR
  where
    0 compare : {uL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      {vL : View name (dependencies (componentDependencies component))} -> (native : L3R48OriginalUndoPair inputs actor component parentL bitL tableL uL vL) ->
      AccumulatorRelated uL (peerStoredUndo native) ->
      (p : Parent name) -> (b : Bool) -> (t : OwnedTable key value (componentProvisions component)) ->
      (u : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
      (v : View name (dependencies (componentDependencies component))) ->
      MkFiber component (peerUndoParent native) (peerUndoBit native) (peerUndoTable native) (Active (peerStoredUndo native) (peerUndoView native)) =
        MkFiber {error} component p b t (Active u v) -> AccumulatorRelated uL u
    compare _ accumulators _ _ _ _ _ Refl = accumulators

    0 readPeer : (uL, uR : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
      (vL, vR : View name (dependencies (componentDependencies component))) ->
      lookupFiber @{nameEq} actor (registry endL) = Just (MkFiber component parentL bitL tableL (Active uL vL)) ->
      lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
        (registry endR) = Just (MkFiber component parentR bitR tableR (Active uR vR)) ->
      AccumulatorRelated uL uR
    readPeer uL uR vL vR activeL activeR =
      readPair uR vR activeR (reachedActiveEpisodePair inputs (physicalPaired cap)
        (reachedFresh (physicalLeft cap)) (reachedFresh (physicalRight cap)) (physicalLeft cap) (physicalRight cap) actor
          (MkL3R65ActiveRow component parentL bitL tableL uL vL activeL))
      where
        0 readPair : (rightUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
          (rightView : View name (dependencies (componentDependencies component))) ->
          lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
            (registry endR) = Just (MkFiber component parentR bitR tableR (Active rightUndo rightView)) ->
          L3R48OriginalUndoPair inputs actor component parentL bitL tableL uL vL -> AccumulatorRelated uL rightUndo
        readPair rightUndo rightView rightFound native =
          compare native (replace {p = AccumulatorRelated uL} (snd (reachedPairResult cap actor
              (MkL3R65ActiveRow component parentL bitL tableL uL vL activeL) native)) (\state => localStateRuntimeReflexive (uL state)))
            parentR bitR tableR rightUndo rightView
            (justInjective (trans (sym (originalUndoLookup (rightOriginalUndo native))) rightFound))

||| Once a retained pair has been selected by its input history, its exact
||| native controls follow: quietness identifies the committed views with
||| actual mapped scans, and actual unperturbed iterator outcomes relate undo.
export
0 reachedOriginalOrdinaryFiber :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ReachedEpisodeInputs protocol inputs -> (actor : name) ->
  (cellL, cellR : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry endL) = Just cellL ->
  lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
    (registry endR) = Just cellR ->
  fiberComponent cellL = fiberComponent cellR ->
  ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent cellL) (fiberParent cellR) ->
  retired cellL = retired cellR ->
  FiberRelatedBy (currentNameBijection (endpointRenaming inputs)) cellL cellR
reachedOriginalOrdinaryFiber {name} {key} {world} {error} {value} {nameEq} {keyEq} {endL} {endR} inputs cap actor
    cellL@(MkFiber component parentL bit tableL lifeL) cellR@(MkFiber _ parentR _ tableR lifeR) foundL foundR Refl parents Refl =
  fst (l3r45OrdinaryQuietEquivalence inputs
    (reachedQuiet (physicalLeft cap)) (reachedHealthy (physicalLeft cap))
    (reachedQuiet (physicalRight cap)) (reachedHealthy (physicalRight cap))
    actor cellL foundL cellR foundR Refl parents Refl)
    (MkL3R45QuietLifeFields (trans (sym (presence (l3r47RenameView (currentNameBijection (endpointRenaming inputs)))
      (targetFiber @{nameEq} @{keyEq} cellL (registry endL)))) (cong isJust targets))
      (l3r47ViewRelatedAtHits (currentNameBijection (endpointRenaming inputs)) targets)
      (reachedOriginalGuardedAccumulator inputs cap actor cellL cellR foundL foundR Refl))
  where
    0 presence : {a, b : Type} -> (f : a -> b) -> (x : Maybe a) -> isJust (map f x) = isJust x
    presence _ Nothing = Refl
    presence _ (Just _) = Refl

    0 targets : map (l3r47RenameView (currentNameBijection (endpointRenaming inputs)))
        (targetFiber @{nameEq} @{keyEq} cellL (registry endL)) =
      targetFiber @{nameEq} @{keyEq} cellR (registry endR)
    targets = l3r47TargetViewAgreement nameEq keyEq (currentNameBijection (endpointRenaming inputs))
      (registry endL) (registry endR) (reachedProviderAgreement inputs cap)
      component parentL parentR bit tableL tableR lifeL lifeR
