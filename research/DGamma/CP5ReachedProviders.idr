module DGamma.CP5ReachedProviders

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AcceptedSupportTruthSpike
import DGamma.CP5AllSupportedMetadataSpike
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R47InstalledDeclares
import DGamma.CP5L3R47ProviderSelectionEquality
import DGamma.CP5L3R47ReachedProviderOfDeclared
import DGamma.CP5L3R47SelectedInstalled
import DGamma.CP5ReachedEpisodeInputs
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Provider selection is determined by the matched Active support and
||| actual provision-totality, before comparing any table payloads.
0 reachedProviderTransfer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (image : name -> name) ->
  (source, target : SystemState name key value world error) ->
  (reached : ReachedFromEmpty name key world error value nameEq keyEq target) ->
  TraceComponentsTotal nameEq keyEq (reachTrace reached) ->
  ((actor : name) -> (cell : Fiber name key value world error) ->
    lookupFiber @{nameEq} actor (registry source) = Just cell -> isActive (fiberLifecycle cell) = True ->
    (peer : Fiber name key value world error **
      (lookupFiber @{nameEq} (image actor) (registry target) = Just peer,
       fiberComponent peer = fiberComponent cell, isActive (fiberLifecycle peer) = True))) ->
  (wanted : key) -> (actor : name) ->
  providerOf @{nameEq} @{keyEq} {value} {world} {error} wanted (registry source) = Just actor ->
  providerOf @{nameEq} @{keyEq} {value} {world} {error} wanted (registry target) = Just (image actor)
reachedProviderTransfer nameEq keyEq image source target reached totality peer wanted actor selected =
  case providerOfSound nameEq keyEq wanted actor (registry source) selected of
    sound => case peer actor (providerOfFiber sound) (providerOfLookup sound) (providerOfActive sound) of
      (cell ** (found, component, active)) =>
        l3r47ReachedProviderOfDeclared nameEq keyEq reached totality (image actor) cell found active wanted
          (replace {p = \code => Elem wanted (dependencies (componentProvisions code))} (sym component)
            (l3r47InstalledDeclares keyEq wanted (providerOfFiber sound) (l3r47SelectedInstalled sound)))

export
0 reachedProviderAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ReachedEpisodeInputs protocol inputs -> (wanted : key) ->
  map (renameForward (currentNameBijection (endpointRenaming inputs)))
    (providerOf @{nameEq} @{keyEq} {value} {world} {error} wanted (registry endL)) =
  providerOf @{nameEq} @{keyEq} {value} {world} {error} wanted (registry endR)
reachedProviderAgreement {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol}
    {endL} {endR} {tapeL} {tapeR} inputs cap wanted =
  l3r47ProviderSelectionEquality (currentNameBijection (endpointRenaming inputs))
    (providerOf @{nameEq} @{keyEq} wanted (registry endL)) (providerOf @{nameEq} @{keyEq} wanted (registry endR))
    (reachedProviderTransfer nameEq keyEq (renameForward (currentNameBijection (endpointRenaming inputs))) endL endR
      (reachedEmptyWitness (physicalRight cap)) (reachedTotal (physicalRight cap)) forward wanted)
    (reachedProviderTransfer nameEq keyEq (renameBackward (currentNameBijection (endpointRenaming inputs))) endR endL
      (reachedEmptyWitness (physicalLeft cap)) (reachedTotal (physicalLeft cap)) backward wanted)
  where
    0 forward : (actor : name) -> (cell : Fiber name key value world error) ->
      lookupFiber @{nameEq} actor (registry endL) = Just cell -> isActive (fiberLifecycle cell) = True ->
      (peer : Fiber name key value world error **
        (lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = Just peer,
         fiberComponent peer = fiberComponent cell, isActive (fiberLifecycle peer) = True))
    forward actor cell found active =
      let 0 supported = trans (reachedSupportActive (physicalLeft cap) actor)
            (trans (l3r47ActiveAtLookup nameEq endL actor cell found) active) in
      case acceptedAllSupportedMetadataForward name key world error value nameEq keyEq protocol tapeL tapeR inputs
        (reachedAligned (physicalLeft cap)) (reachedAligned (physicalRight cap)) (reachedDiscipline (physicalLeft cap))
        (reachedEmpty0 (physicalLeft cap)) (reachedFresh (physicalLeft cap)) (reachedFresh (physicalRight cap))
        actor cell found supported of
          (peer ** (peerFound, same, _)) => (peer ** (peerFound, same,
            trans (sym (l3r47ActiveAtLookup nameEq endR _ peer peerFound))
              (trans (sym (reachedSupportActive (physicalRight cap) _))
                (acceptedSupportedTruthForwardPaired name key world error value nameEq keyEq protocol tapeL tapeR inputs
                  (physicalPaired cap) (reachedAligned (physicalLeft cap)) (reachedAligned (physicalRight cap))
                  (reachedDiscipline (physicalLeft cap)) (reachedEmpty0 (physicalLeft cap))
                  (reachedFresh (physicalLeft cap)) (reachedFresh (physicalRight cap)) actor supported))))

    0 backward : (actor : name) -> (cell : Fiber name key value world error) ->
      lookupFiber @{nameEq} actor (registry endR) = Just cell -> isActive (fiberLifecycle cell) = True ->
      (peer : Fiber name key value world error **
        (lookupFiber @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) (registry endL) = Just peer,
         fiberComponent peer = fiberComponent cell, isActive (fiberLifecycle peer) = True))
    backward actor cell found active =
      let 0 supported = trans (reachedSupportActive (physicalRight cap) actor)
            (trans (l3r47ActiveAtLookup nameEq endR actor cell found) active) in
      case acceptedAllSupportedMetadataBackward name key world error value nameEq keyEq protocol tapeL tapeR inputs
        (reachedAligned (physicalLeft cap)) (reachedAligned (physicalRight cap)) (reachedDiscipline (physicalRight cap))
        (reachedEmpty0 (physicalLeft cap)) (reachedFresh (physicalLeft cap)) (reachedFresh (physicalRight cap))
        actor cell found supported of
          (peer ** (peerFound, same, _)) => (peer ** (peerFound, same,
            trans (sym (l3r47ActiveAtLookup nameEq endL _ peer peerFound))
              (trans (sym (reachedSupportActive (physicalLeft cap) _))
                (acceptedSupportedTruthBackwardPaired name key world error value nameEq keyEq protocol tapeL tapeR inputs
                  (physicalPaired cap) (reachedAligned (physicalLeft cap)) (reachedAligned (physicalRight cap))
                  (reachedDiscipline (physicalRight cap)) (reachedEmpty0 (physicalLeft cap))
                  (reachedFresh (physicalLeft cap)) (reachedFresh (physicalRight cap)) actor supported))))
