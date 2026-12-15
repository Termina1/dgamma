module DGamma.CP5L3R25ForwardRetainedCoordinate

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R24ResidentPeer
import DGamma.CP5L3R25LeftMustMap
import DGamma.CP5L3R25RetainedNotDiscarded
import DGamma.CP5L3R25SameStampSameActor
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The original forward map has to name the consumed retained right peer,
||| not merely a resident with the same component or a historical raw name.
public export
0 l3r25ForwardRetainedCoordinate :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right} ->
  (endpoint : CurrentEndpointRenaming nameEq keyEq mapping left right registrations) ->
  (scans : L3R22PairedNativeScan nameEq mapping Z emptyRegistrationIndex left (leftFinalIndex registrations)
    Z emptyRegistrationIndex right (rightFinalIndex registrations) [] []) ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations registrations) = Just stamp ->
  (from, to : RegistrationEvent name key world error value) -> Elem from (leftEvents scans) ->
  eventChildGeneration from = stamp -> RegistrationEventMatch mapping from to ->
  L3R24ResidentPeer nameEq finalR (rightFinalIndex registrations) to ->
  renameForward (currentNameBijection endpoint) actor = eventChild to
l3r25ForwardRetainedCoordinate {mapping} {registrations} endpoint scans actor stamp found from to retained exact matched living =
  case l3r25LeftMustMap endpoint actor stamp found
    (\discarded => l3r25RetainedNotDiscarded (nativeLeft scans) from retained
      (replace {p = \generation => Elem generation (leftDeletedGenerations registrations)} (sym exact) discarded)) of
    (peer ** (mapped, peerFound)) => l3r25SameStampSameActor (nativeRight scans)
      (renameForward (currentNameBijection endpoint) actor) (eventChild to) peer (eventChildGeneration to)
      peerFound (fst living)
      (trans (sym mapped) (trans (cong (generationForward mapping) (sym exact)) (matchedChildGeneration matched)))
