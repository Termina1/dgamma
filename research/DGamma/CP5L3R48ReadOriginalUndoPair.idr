module DGamma.CP5L3R48ReadOriginalUndoPair

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableAllNameStatic
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R45ForwardStaticLookup
import DGamma.CP5L3R46OriginalActiveAgreement
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R47ActiveNotVestigial
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48ReadOriginalUndo
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Given one literal Active lookup, get its actual ordinary peer via R43
||| and derive Active there via R46. Then run the unilateral original fold
||| twice. This needs neither a paired-phase premise nor an origin relation.
public export
0 l3r48ReadOriginalUndoPair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  L3R43PortableStaticDemand inputs -> (protocol : RegistrationProtocol key value world error) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL -> AlignedTransitions name key world error value nameEq keyEq tapeR ->
  RegistrationDiscipline protocol nameEq tapeL -> RegistrationDiscipline protocol nameEq tapeR ->
  registryWellFormed @{nameEq} @{keyEq} initial = True -> bindings (registry initial) = [] ->
  quiet @{nameEq} @{keyEq} endL = True -> quiet @{nameEq} @{keyEq} endR = True ->
  noFailedFibers endL = True -> noFailedFibers endR = True ->
  TraceComponentsTotal nameEq keyEq tapeL -> TraceComponentsTotal nameEq keyEq tapeR ->
  (actor : name) -> (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  lookupFiber @{nameEq} actor (registry endL) = Just (MkFiber component parent bit table (Active undo view)) ->
  L3R48OriginalUndoPair inputs actor component parent bit table undo view
l3r48ReadOriginalUndoPair {name} {key} {world} {error} {value} {nameEq} {keyEq} {endL} {endR} {tapeL} {tapeR}
    inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty quietL quietR noFailureL noFailureR
    totalL totalR actor component parent bit table undo view found =
  case l3r45ForwardStaticLookup inputs actor (MkFiber component parent bit table (Active undo view)) found
    (l3r47ActiveNotVestigial (MkFiber component parent bit table (Active undo view)) found Refl)
    (l3r43PortableAllNameStatic inputs empty alignedL alignedR demand actor) of
    (peer ** (peerFound, sameComponent, parents, bits)) => seePeer peer peerFound sameComponent parents bits
      (trans (sym (l3r47ActiveAtLookup nameEq endR
        (renameForward (currentNameBijection (endpointRenaming inputs)) actor) peer peerFound))
        (trans (sym (l3r46OriginalActiveAgreement inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
          quietL quietR noFailureL noFailureR totalL totalR actor))
          (l3r47ActiveAtLookup nameEq endL actor (MkFiber component parent bit table (Active undo view)) found)))
  where
    0 seePeer : (peer : Fiber name key value world error) ->
      lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = Just peer ->
      component = fiberComponent peer ->
      ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) parent (fiberParent peer) ->
      bit = retired peer -> isActive (fiberLifecycle peer) = True ->
      L3R48OriginalUndoPair inputs actor component parent bit table undo view
    seePeer (MkFiber _ peerParent peerBit peerTable (Active peerUndo peerView)) peerFound Refl parents bits _ =
      MkL3R48OriginalUndoPair peerParent peerBit peerTable peerUndo peerView parents bits
        (l3r48ReadOriginalUndo nameEq keyEq actor tapeL alignedL empty component parent bit table undo view found)
        (l3r48ReadOriginalUndo nameEq keyEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
          tapeR alignedR empty component peerParent peerBit peerTable peerUndo peerView peerFound)
    seePeer (MkFiber _ _ _ _ (Inactive _)) _ _ _ _ active = void (uninhabited active)
    seePeer (MkFiber _ _ _ _ (Reloading _ _ _)) _ _ _ _ active = void (uninhabited active)
    seePeer (MkFiber _ _ _ _ (Unloading _ _ _)) _ _ _ _ active = void (uninhabited active)
