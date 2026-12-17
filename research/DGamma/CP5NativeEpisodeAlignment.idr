module DGamma.CP5NativeEpisodeAlignment

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AcceptedSupportTruthSpike
import DGamma.CP5AllSupportedMetadataSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48ReadOriginalUndo
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65ReadActiveRow
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the two actual surviving program spines using only the already
||| accepted support transport. In particular, never ask the discarded
||| closing births for an all-name original control relation (Thm 73(2),
||| lines 2351–2361).
export
0 nativeActiveEpisodePair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  GeneratedOrchestrationPaired name key world error value nameEq tapeL tapeR
    (generatedGenerationBijection inputs) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq tapeL ->
  UniqueRawNameInsertions name key world error value nameEq keyEq tapeR ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq tapeL ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq tapeR ->
  (actor : name) -> (row : L3R65ActiveRow nameEq endL actor) ->
  L3R48OriginalUndoPair inputs actor (activeComponent row) (activeParent row)
    (activeBit row) (activeTable row) (activeUndo row) (activeView row)
nativeActiveEpisodePair {name} {key} {world} {error} {value} {nameEq} {keyEq}
    {protocol} {endL} {endR} {tapeL} {tapeR} inputs matched uniqueL uniqueR bundleL bundleR actor
    (MkL3R65ActiveRow component parent bit table undo view found) =
  case acceptedAllSupportedMetadataForward name key world error value nameEq keyEq protocol
      tapeL tapeR inputs (replayAligned bundleL) (replayAligned bundleR) (replayDiscipline bundleL)
      (replayInitialEmpty bundleL) uniqueL uniqueR actor (MkFiber component parent bit table (Active undo view))
      found supportedL of
    (peer ** (peerFound, components, parents)) =>
      extract peer peerFound components parents
        (trans (sym (l3r47ActiveAtLookup nameEq endR
          (renameForward (currentNameBijection (endpointRenaming inputs)) actor) peer peerFound))
          (trans (sym (replaySupportMatchesActive bundleR
            (renameForward (currentNameBijection (endpointRenaming inputs)) actor))) supportedR))
  where
    0 supportedL : isSupported @{nameEq} @{keyEq} actor endL = True
    supportedL = trans (replaySupportMatchesActive bundleL actor)
      (l3r47ActiveAtLookup nameEq endL actor (MkFiber component parent bit table (Active undo view)) found)

    0 supportedR : isSupported @{nameEq} @{keyEq}
      (renameForward (currentNameBijection (endpointRenaming inputs)) actor) endR = True
    supportedR = acceptedSupportedTruthForwardPaired name key world error value nameEq keyEq protocol tapeL tapeR inputs matched
      (replayAligned bundleL) (replayAligned bundleR) (replayDiscipline bundleL)
      (replayInitialEmpty bundleL) uniqueL uniqueR actor supportedL

    0 relatedParents : (source, target : Parent name) ->
      target = supportMapParent name (renameForward (currentNameBijection (endpointRenaming inputs))) source ->
      ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) source target
    relatedParents Root _ Refl = RootsRelated
    relatedParents (ChildOf _) _ Refl = ChildrenRelated Refl

    0 extract : (peer : Fiber name key value world error) ->
      lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
        (registry endR) = Just peer ->
      fiberComponent peer = component ->
      fiberParent peer = supportMapParent name (renameForward (currentNameBijection (endpointRenaming inputs))) parent ->
      isActive (fiberLifecycle peer) = True ->
      L3R48OriginalUndoPair inputs actor component parent bit table undo view
    extract (MkFiber _ peerParent peerBit peerTable (Active peerUndo peerView)) peerFound Refl parents _ =
      MkL3R48OriginalUndoPair peerParent peerBit peerTable peerUndo peerView (relatedParents parent peerParent parents)
        (trans (computedSupportNotRetired name key world error value nameEq keyEq endL actor
          (MkFiber component parent bit table (Active undo view)) found supportedL)
          (sym (computedSupportNotRetired name key world error value nameEq keyEq endR
            (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
            (MkFiber component peerParent peerBit peerTable (Active peerUndo peerView)) peerFound supportedR)))
        (l3r48ReadOriginalUndo nameEq keyEq actor tapeL (replayAligned bundleL)
          (replayInitialEmpty bundleL) component parent bit table undo view found)
        (l3r48ReadOriginalUndo nameEq keyEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
          tapeR (replayAligned bundleR) (replayInitialEmpty bundleR)
          component peerParent peerBit peerTable peerUndo peerView peerFound)
    extract (MkFiber _ _ _ _ (Inactive _)) _ _ _ Refl impossible
    extract (MkFiber _ _ _ _ (Reloading _ _ _)) _ _ _ Refl impossible
    extract (MkFiber _ _ _ _ (Unloading _ _ _)) _ _ _ Refl impossible

||| Exhaustion of a grouped effect word needs support reflection, even if a
||| generated actor on the right was never mentioned in the left word so far.
export
0 nativeActiveFromRight :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  GeneratedOrchestrationPaired name key world error value nameEq tapeL tapeR
    (generatedGenerationBijection inputs) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq tapeL ->
  UniqueRawNameInsertions name key world error value nameEq keyEq tapeR ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq tapeL ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq tapeR ->
  (actor : name) -> L3R65ActiveRow nameEq endR actor ->
  L3R65ActiveRow nameEq endL (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)
nativeActiveFromRight {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol}
    {endL} {endR} {tapeL} {tapeR} inputs matched uniqueL uniqueR bundleL bundleR actor
    (MkL3R65ActiveRow component parent bit table undo view found) =
  l3r65ReadActiveRow nameEq endL (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)
    (trans (sym (replaySupportMatchesActive bundleL
      (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)))
      (acceptedSupportedTruthBackwardPaired name key world error value nameEq keyEq protocol tapeL tapeR inputs matched
        (replayAligned bundleL) (replayAligned bundleR) (replayDiscipline bundleR)
        (replayInitialEmpty bundleR) uniqueL uniqueR actor
        (trans (replaySupportMatchesActive bundleR actor)
          (l3r47ActiveAtLookup nameEq endR actor (MkFiber component parent bit table (Active undo view)) found))))

||| Only the already accepted trace capital. The grouped effect fold is not
||| given a matched run, an endpoint agreement, or an alignment of discarded
||| closing births.
public export
record NativeEpisodeInputs
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, endL, endR : SystemState name key value world error}
  {tapeL : Transitions initial endL} {tapeR : Transitions initial endR}
  (protocol : RegistrationProtocol key value world error)
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) where
  constructor MkNativeEpisodeInputs
  0 nativeLeftReplay : ReplayInvariantBundle name key world error value protocol nameEq keyEq tapeL
  0 nativeRightReplay : ReplayInvariantBundle name key world error value protocol nameEq keyEq tapeR
  0 nativeLeftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq tapeL
  0 nativeRightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq tapeR
  0 nativePaired : GeneratedOrchestrationPaired name key world error value nameEq tapeL tapeR
    (generatedGenerationBijection inputs)
