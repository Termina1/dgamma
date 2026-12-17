module DGamma.CP5L3R25FixedParentCoordinates

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5L3R25SameStampSameActor
import Decidable.Equality

%default total
%unbound_implicits off

||| At the parent query, vestigiality is excluded by a real present child,
||| not by assuming the parent's own birth was retained. The historical
||| parent-stamp equation then determines the original raw parent image.
public export
0 l3r25FixedParentCoordinates :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right} ->
  {eventsR : List (RegistrationEvent name key world error value)} ->
  (endpoint : CurrentEndpointRenaming nameEq keyEq mapping left right registrations) ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex right (rightFinalIndex registrations) eventsR ->
  (childL, parentL, parentR : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} childL (registry finalL) = Just cell -> fiberParent cell = ChildOf parentL ->
  (stampL, stampR : RegistrationGeneration name) -> generationForward mapping stampL = stampR ->
  lookupCurrentGeneration @{nameEq} parentL (leftFinalGenerations registrations) = Just stampL ->
  lookupCurrentGeneration @{nameEq} parentR (rightFinalGenerations registrations) = Just stampR ->
  ( renameForward (currentNameBijection endpoint) parentL = parentR,
    renameBackward (currentNameBijection endpoint) parentR = parentL )
l3r25FixedParentCoordinates {name} {key} {world} {error} {value} {nameEq} {finalL} endpoint scanR
  childL parentL parentR cell childFound owned stampL stampR historic seenL seenR =
    case leftCurrentGenerationMapped endpoint parentL stampL seenL of
      Left vestigial => void (noChildLookupParentDistinct nameEq parentL childL cell (registry finalL)
        (vestigialHasNoChild vestigial) childFound owned)
      Right (mapped ** (exact, mappedFound)) =>
        keep (l3r25SameStampSameActor scanR (renameForward (currentNameBijection endpoint) parentL) parentR
          mapped stampR mappedFound seenR (trans (sym exact) historic))
  where
    0 keep : renameForward (currentNameBijection endpoint) parentL = parentR ->
      ( renameForward (currentNameBijection endpoint) parentL = parentR,
        renameBackward (currentNameBijection endpoint) parentR = parentL )
    keep same = (same, trans (cong (renameBackward (currentNameBijection endpoint)) (sym same))
      (renameLeftInverse (currentNameBijection endpoint) parentL))
