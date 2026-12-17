module DGamma.CP5ExactQuietControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R45OrdinaryQuietEquivalence
import DGamma.CP5L3R45OrdinaryQuietGap

import DGamma.CP5L3R45QuietLifeFields
import DGamma.CP5L3R47OrdinaryAccumulatorField
import DGamma.CP5L3R47RenameView
import DGamma.CP5L3R47TargetViewAgreement
import DGamma.CP5L3R47ViewRelatedAtHits
import DGamma.CP5ReachedPruneInputs
import DGamma.CP5ReachedProviders
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 ReachedAccumulatorPair : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> NameBijection name -> SystemState name key value world error ->
  SystemState name key value world error -> Type
ReachedAccumulatorPair {name} {key} {world} {error} {value} ne rho endL endR =
  (actor : name) -> (cellL, cellR : Fiber name key value world error) ->
  lookupFiber @{ne} actor (registry endL) = Just cellL ->
  lookupFiber @{ne} (renameForward rho actor) (registry endR) = Just cellR ->
  (componentEq : fiberComponent cellL = fiberComponent cellR) -> L3R47OrdinaryAccumulatorField cellL cellR componentEq

||| Native quietness recovers each committed view from the mapped provider
||| scan; on live pairs use the pointwise saved accumulator comparison.
export
0 exactQuietOrdinaryControls : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ReachedPruneInputs protocol inputs -> ReachedAccumulatorPair nameEq (currentNameBijection (endpointRenaming inputs)) endL endR ->
  ReachedOrdinaryPair nameEq (currentNameBijection (endpointRenaming inputs)) endL endR
exactQuietOrdinaryControls {name} {key} {world} {error} {value} {nameEq} {keyEq} {endL} {endR} inputs cap accumulators actor
    cellL@(MkFiber component parentL bit tableL lifeL) cellR@(MkFiber _ parentR _ tableR lifeR) foundL foundR Refl parents Refl =
  fst (l3r45OrdinaryQuietEquivalence inputs
    (pruneQuiet (pruneSourceL cap)) (pruneHealthy (pruneSourceL cap))
    (pruneQuiet (pruneSourceR cap)) (pruneHealthy (pruneSourceR cap))
    actor cellL foundL cellR foundR Refl parents Refl)
    (MkL3R45QuietLifeFields (trans (sym (presence (l3r47RenameView (currentNameBijection (endpointRenaming inputs)))
      (targetFiber @{nameEq} @{keyEq} cellL (registry endL)))) (cong isJust targets))
      (l3r47ViewRelatedAtHits (currentNameBijection (endpointRenaming inputs)) targets)
      (accumulators actor cellL cellR foundL foundR Refl))
  where
    0 presence : {a, b : Type} -> (f : a -> b) -> (x : Maybe a) -> isJust (map f x) = isJust x
    presence _ Nothing = Refl
    presence _ (Just _) = Refl

    0 targets : map (l3r47RenameView (currentNameBijection (endpointRenaming inputs)))
        (targetFiber @{nameEq} @{keyEq} cellL (registry endL)) =
      targetFiber @{nameEq} @{keyEq} cellR (registry endR)
    targets = l3r47TargetViewAgreement nameEq keyEq (currentNameBijection (endpointRenaming inputs))
      (registry endL) (registry endR) (pruneProviderAgreement inputs cap)
      component parentL parentR bit tableL tableR lifeL lifeR
