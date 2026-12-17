module DGamma.CP5L3R25BackwardRetainedCoordinate

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R24ResidentPeer
import DGamma.CP5L3R25RightMustMap
import DGamma.CP5L3R25RetainedNotDiscarded
import DGamma.CP5L3R25SameStampSameActor
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the original backward field and the inverse of the very same
||| consumed historical match. No independent peer is selected.
public export
0 l3r25BackwardRetainedCoordinate :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right} ->
  (endpoint : CurrentEndpointRenaming nameEq keyEq mapping left right registrations) ->
  (scans : L3R22PairedNativeScan nameEq mapping Z emptyRegistrationIndex left (leftFinalIndex registrations)
    Z emptyRegistrationIndex right (rightFinalIndex registrations) [] []) ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations registrations) = Just stamp ->
  (from, to : RegistrationEvent name key world error value) -> Elem from (rightEvents scans) ->
  eventChildGeneration from = stamp -> RegistrationEventMatch mapping to from ->
  L3R24ResidentPeer nameEq finalL (leftFinalIndex registrations) to ->
  renameBackward (currentNameBijection endpoint) actor = eventChild to
l3r25BackwardRetainedCoordinate {mapping} {registrations} endpoint scans actor stamp found from to retained exact matched living =
  case l3r25RightMustMap endpoint actor stamp found
    (\discarded => l3r25RetainedNotDiscarded (nativeRight scans) from retained
      (replace {p = \generation => Elem generation (rightDeletedGenerations registrations)} (sym exact) discarded)) of
    (peer ** (mapped, peerFound)) => l3r25SameStampSameActor (nativeLeft scans)
      (renameBackward (currentNameBijection endpoint) actor) (eventChild to) peer (eventChildGeneration to)
      peerFound (fst living)
      (trans (sym mapped) (trans (cong (generationBackward mapping) (trans (sym exact) (sym (matchedChildGeneration matched))))
        (generationLeftInverse mapping (eventChildGeneration to))))
