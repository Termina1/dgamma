module DGamma.CP5ReachedDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R52MappedScanHit
import DGamma.CP5L3R52OriginalEndpointProvider
import DGamma.CP5L3R52ReachedPrecedenceRank
import DGamma.CP5L3R52ViewProviderAt
import DGamma.CP5L3R53OwnedProviderRead
import DGamma.CP5L3R53QuietActiveProvider
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5ReachedEpisodeAlignment
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedProviders
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Descend through the exact dependency occurrence in both real committed
||| views. The provider pair is selected by support and A9, never by an
||| assumed equality of either its payloads or its finished local run.
export
0 reachedDemand :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions first endL} -> {tapeR : Transitions first endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} -> {actor : name} ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  ReachedEpisodeInputs protocol inputs ->
  (wanted : key) -> (position : Elem wanted (dependencies (componentDependencies component))) ->
  (provider : L3R65ActiveRow nameEq endL (l3r52ViewProviderAt viewL position) **
    peer : L3R48OriginalUndoPair inputs (l3r52ViewProviderAt viewL position) (activeComponent provider)
      (activeParent provider) (activeBit provider) (activeTable provider) (activeUndo provider) (activeView provider) **
    lower : Nat ** upper : Nat ** observed : value wanted **
    ( registrationRank protocol (activeComponent provider) = Just lower,
      registrationRank protocol component = Just upper, LT lower upper,
      providerValueAt @{nameEq} @{keyEq} (l3r52ViewProviderAt viewL position) wanted endL = Just observed,
      lookupBinding @{keyEq} wanted (ownedValues (activeTable provider)) = Just observed,
      providerValueAt @{nameEq} @{keyEq} (l3r52ViewProviderAt (peerUndoView pair) position) wanted endR =
        lookupBinding @{keyEq} wanted (ownedValues (peerUndoTable peer)) ))
reachedDemand {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol}
    {endL} {endR} {inputs} {actor} {component} {parentL} {bitL} {tableL} {undoL} {viewL} pair cap wanted position =
  case l3r52OriginalEndpointProvider (leftOriginalUndo pair) (reachedAligned (physicalLeft cap))
      (reachedValid0 (physicalLeft cap)) (reachedQuiet (physicalLeft cap)) wanted position of
    (observed ** snapL ** (scanL, active, declares)) =>
      case l3r52OriginalEndpointProvider (rightOriginalUndo pair) (reachedAligned (physicalRight cap))
          (reachedValid0 (physicalRight cap)) (reachedQuiet (physicalRight cap)) wanted position of
        (_ ** _ ** (scanR, _, _)) =>
          case l3r53QuietActiveProvider snapL (reachedQuiet (physicalLeft cap)) of
            (providerCode ** parent ** bit ** table ** undo ** view ** (shape, found, valueFound)) =>
              case l3r52ReachedPrecedenceRank nameEq keyEq protocol (reachedEmptyWitness (physicalLeft cap))
                  (reachedDiscipline (physicalLeft cap)) {provider = l3r52ViewProviderAt viewL position} {consumer = actor}
                  (MkPrecedenceEdge wanted (stableValueFiber snapL) (MkFiber component parentL bitL tableL (Active undoL viewL))
                    (stableValueFound snapL) (originalUndoLookup (leftOriginalUndo pair)) declares position) of
                (lower ** upper ** (providerRank, consumerRank, smaller)) =>
                  (MkL3R65ActiveRow providerCode parent bit table undo view found ** _ ** lower ** upper ** observed **
                    ( trans (sym (cong (registrationRank protocol . fiberComponent) shape)) providerRank,
                      consumerRank, smaller, stableValuePresent snapL, valueFound,
                      rightRead providerCode parent bit table undo view found
                        (l3r52MappedScanHit (currentNameBijection (endpointRenaming inputs))
                          (reachedProviderAgreement inputs cap wanted) scanL scanR)))
  where
    0 rightRead : (code : Component key value world error) -> (p : Parent name) -> (b : Bool) ->
      (t : OwnedTable key value (componentProvisions code)) ->
      (u : LocalState key value world (componentProvisions code) -> LocalState key value world (componentProvisions code)) ->
      (v : View name (dependencies (componentDependencies code))) ->
      (found : lookupFiber @{nameEq} (l3r52ViewProviderAt viewL position) (registry endL) =
        Just (MkFiber code p b t (Active u v))) ->
      renameForward (currentNameBijection (endpointRenaming inputs)) (l3r52ViewProviderAt viewL position) =
        l3r52ViewProviderAt (peerUndoView pair) position ->
      providerValueAt @{nameEq} @{keyEq} (l3r52ViewProviderAt (peerUndoView pair) position) wanted endR =
        lookupBinding @{keyEq} wanted (ownedValues (peerUndoTable (reachedActiveEpisodePair inputs (physicalPaired cap)
          (reachedFresh (physicalLeft cap)) (reachedFresh (physicalRight cap)) (physicalLeft cap) (physicalRight cap)
          (l3r52ViewProviderAt viewL position) (MkL3R65ActiveRow code p b t u v found))))
    rightRead code p b t u v found mapped = read (reachedActiveEpisodePair inputs (physicalPaired cap)
        (reachedFresh (physicalLeft cap)) (reachedFresh (physicalRight cap)) (physicalLeft cap) (physicalRight cap)
        (l3r52ViewProviderAt viewL position) (MkL3R65ActiveRow code p b t u v found))
      where
        0 read : (native : L3R48OriginalUndoPair inputs (l3r52ViewProviderAt viewL position) code p b t u v) ->
          providerValueAt @{nameEq} @{keyEq} (l3r52ViewProviderAt (peerUndoView pair) position) wanted endR =
          lookupBinding @{keyEq} wanted (ownedValues (peerUndoTable native))
        read native = trans (cong (\owner => providerValueAt @{nameEq} @{keyEq} {value} {world} {error} owner wanted endR) (sym mapped))
          (l3r53OwnedProviderRead nameEq keyEq (renameForward (currentNameBijection (endpointRenaming inputs))
            (l3r52ViewProviderAt viewL position)) wanted endR
            (MkFiber code (peerUndoParent native) (peerUndoBit native) (peerUndoTable native)
              (Active (peerStoredUndo native) (peerUndoView native))) (originalUndoLookup (rightOriginalUndo native)))
