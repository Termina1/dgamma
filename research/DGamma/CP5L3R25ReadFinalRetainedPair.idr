module DGamma.CP5L3R25ReadFinalRetainedPair

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5L3R25FinalRetainedPair
import DGamma.CP5L3R25FixedParentCoordinates
import DGamma.CP5L3R25ResidentRetainedProvenance
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Relate the two real final cells, not reconstructed controls. Agreement
||| of components is from the consumed birth match; agreement of parent
||| coordinates uses the exact still-current parent stamps of that match.
public export
0 l3r25ReadFinalRetainedPair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right} ->
  {eventL, eventR : RegistrationEvent name key world error value} ->
  (endpoint : CurrentEndpointRenaming nameEq keyEq mapping left right registrations) ->
  L3R22PairedNativeScan nameEq mapping Z emptyRegistrationIndex left (leftFinalIndex registrations)
    Z emptyRegistrationIndex right (rightFinalIndex registrations) [] [] ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  (match : L3R22SurvivingMatch nameEq mapping left right eventL eventR) ->
  lookupCurrentGeneration @{nameEq} (eventChild eventL) (leftFinalGenerations registrations) = Just (eventChildGeneration eventL) ->
  lookupCurrentGeneration @{nameEq} (eventChild eventR) (rightFinalGenerations registrations) = Just (eventChildGeneration eventR) ->
  L3R25FinalRetainedPair nameEq (currentNameBijection endpoint) finalL finalR
    (leftFinalIndex registrations) (rightFinalIndex registrations) (retainedMatch match)
l3r25ReadFinalRetainedPair {eventL} {eventR} endpoint scanned alignedL alignedR match seenL seenR =
  case l3r25ResidentRetainedProvenance (nativeLeft scanned) alignedL (cutL match) (markerL match) seenL of
    (cellL ** (foundL, compL, parentL, stampL)) =>
      case l3r25ResidentRetainedProvenance (nativeRight scanned) alignedR (cutR match) (markerR match) seenR of
        (cellR ** (foundR, compR, parentR, stampR)) =>
          case l3r25FixedParentCoordinates endpoint (nativeRight scanned) (eventChild eventL) (eventParent eventL)
            (eventParent eventR) cellL foundL parentL (activationParentGeneration (leftMatchedActivation (retainedMatch match)))
            (activationParentGeneration (rightMatchedActivation (retainedMatch match)))
            (matchedParentGeneration (retainedMatch match)) stampL stampR of
            (forward, backward) => MkL3R25FinalRetainedPair cellL cellR foundL foundR compL compR
              (trans compL (trans (matchedComponent (retainedMatch match)) (sym compR))) parentL parentR stampL stampR forward backward
              (replace {p = \rightParent => ParentRelatedBy (currentNameBijection endpoint) (fiberParent cellL) rightParent} (sym parentR)
                (replace {p = \leftParent => ParentRelatedBy (currentNameBijection endpoint) leftParent (ChildOf (eventParent eventR))}
                  (sym parentL) (ChildrenRelated forward)))
