module DGamma.CP5NativeEpisodeControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import DGamma.CP5AcceptedSupportTruthSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R47ProviderOfInstalled
import DGamma.CP5L3R47SelectedInstalled
import DGamma.CP5L3R47ProviderSelectionEquality
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65ReadActiveRow
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5NativeEpisodeProjectedAlignment
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A provider scan (not a general registry lookup) only queries an Active
||| row and its installed key. Exact projected rows and Active membership
||| therefore transport these observations without matching inactive fields.
0 nativeProviderTransport :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (image : name -> name) ->
  (left, right : SystemState name key value world error) ->
  registryWellFormed @{nameEq} @{keyEq} right = True ->
  ((actor : name) -> supportedActiveAt @{nameEq} actor left = True ->
    supportedActiveAt @{nameEq} (image actor) right = True) ->
  ((actor : name) -> bindings (effectTables (projectEffectState @{nameEq} left) actor) =
    bindings (effectTables (projectEffectState @{nameEq} right) (image actor))) ->
  (wanted : key) -> (actor : name) ->
  providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    wanted (registry left) = Just actor ->
  providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    wanted (registry right) = Just (image actor)
nativeProviderTransport {name} {key} {world} {error} {value} nameEq keyEq image left right valid active rows wanted actor selected =
  case providerOfSound nameEq keyEq wanted actor (registry left) selected of
    source => target source (l3r65ReadActiveRow nameEq right (image actor)
      (active actor (trans (l3r47ActiveAtLookup nameEq left actor (providerOfFiber source) (providerOfLookup source))
        (providerOfActive source))))
  where
    0 sameMember : (l, r : CoeffectContext key value) -> bindings l = bindings r ->
      memberKey @{keyEq} wanted l = memberKey @{keyEq} wanted r
    sameMember (MkCoeffectContext _ _) (MkCoeffectContext _ _) eq =
      cong (\entries => isJust (lookupEntries @{keyEq} {value = value} wanted entries)) eq

    0 target : ProviderOfSound name key world error value nameEq keyEq wanted actor (registry left) ->
      L3R65ActiveRow nameEq right (image actor) ->
      providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        wanted (registry right) = Just (image actor)
    target source (MkL3R65ActiveRow comp parent bit table undo view found) =
      l3r47ProviderOfInstalled nameEq keyEq wanted (registry right)
        (registryWellFormedPairwiseOpenAnchor nameEq keyEq right valid) (image actor)
        (MkFiber comp parent bit table (Active undo view)) found Refl
        (trans (sym (sameMember (ownedValues (fiberTable (providerOfFiber source))) (ownedValues table)
           (trans (sym (cong bindings (projectedActorTable nameEq actor left (providerOfFiber source) (providerOfLookup source))))
             (trans (rows actor) (cong bindings (projectedActorTable nameEq (image actor) right
               (MkFiber comp parent bit table (Active undo view)) found))))))
          (l3r47SelectedInstalled source))

||| Every committed provider scan agrees in its actual source coordinate.
||| Failure of a scan is included: the opposite scan would give a hit by
||| applying the established backward transport.
export
0 nativeOriginalProviderAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  NativeEpisodeInputs protocol inputs -> (wanted : key) ->
  map (renameForward (currentNameBijection (endpointRenaming inputs)))
    (providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry endL)) =
  providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry endR)
nativeOriginalProviderAgreement {name} {key} {world} {error} {value} {nameEq} {keyEq}
    {protocol} {endL} {endR} {tapeL} {tapeR} inputs cap wanted =
  l3r47ProviderSelectionEquality (currentNameBijection (endpointRenaming inputs))
    (providerOf @{nameEq} @{keyEq} wanted (registry endL))
    (providerOf @{nameEq} @{keyEq} wanted (registry endR))
    (nativeProviderTransport nameEq keyEq (renameForward (currentNameBijection (endpointRenaming inputs))) endL endR
      (replayFinalWellFormed (nativeRightReplay cap)) activeForward
      (cutRows (nativeOriginalProjectedCut inputs cap)) wanted)
    (nativeProviderTransport nameEq keyEq (renameBackward (currentNameBijection (endpointRenaming inputs))) endR endL
      (replayFinalWellFormed (nativeLeftReplay cap)) activeBackward rowsBackward wanted)
  where
    0 activeForward : (actor : name) -> supportedActiveAt @{nameEq} actor endL = True ->
      supportedActiveAt @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) endR = True
    activeForward actor active = trans (sym (replaySupportMatchesActive (nativeRightReplay cap) _))
      (acceptedSupportedTruthForward name key world error value nameEq keyEq protocol tapeL tapeR inputs (nativeMatched cap)
        (replayAligned (nativeLeftReplay cap)) (replayAligned (nativeRightReplay cap))
        (replayDiscipline (nativeLeftReplay cap)) (replayInitialEmpty (nativeLeftReplay cap))
        (nativeLeftUnique cap) (nativeRightUnique cap) actor
        (trans (replaySupportMatchesActive (nativeLeftReplay cap) actor) active))

    0 activeBackward : (actor : name) -> supportedActiveAt @{nameEq} actor endR = True ->
      supportedActiveAt @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) endL = True
    activeBackward actor active = trans (sym (replaySupportMatchesActive (nativeLeftReplay cap) _))
      (acceptedSupportedTruthBackward name key world error value nameEq keyEq protocol tapeL tapeR inputs (nativeMatched cap)
        (replayAligned (nativeLeftReplay cap)) (replayAligned (nativeRightReplay cap))
        (replayDiscipline (nativeRightReplay cap)) (replayInitialEmpty (nativeRightReplay cap))
        (nativeLeftUnique cap) (nativeRightUnique cap) actor
        (trans (replaySupportMatchesActive (nativeRightReplay cap) actor) active))

    0 rowsBackward : (actor : name) -> bindings (effectTables (projectEffectState @{nameEq} endR) actor) =
      bindings (effectTables (projectEffectState @{nameEq} endL)
        (renameBackward (currentNameBijection (endpointRenaming inputs)) actor))
    rowsBackward actor = sym (trans
      (cutRows (nativeOriginalProjectedCut inputs cap) (renameBackward (currentNameBijection (endpointRenaming inputs)) actor))
      (cong (\owner => bindings (effectTables (projectEffectState @{nameEq} endR) owner))
        (renameRightInverse (currentNameBijection (endpointRenaming inputs)) actor)))
