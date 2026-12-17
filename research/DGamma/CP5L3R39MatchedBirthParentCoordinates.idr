module DGamma.CP5L3R39MatchedBirthParentCoordinates

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R39FrameRetainedBirthParent
import DGamma.CP5L3R39ParentCoordinateEquivalence
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Use a native retained-event match and two exact current child stamps,
||| not ordered controls or an assumption equating endpoint fibers.
public export
0 l3r39MatchedBirthParentCoordinates :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {history : RegistrationGenerationBijection name} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {tree : RegistrationCorrespondenceByGeneration nameEq history tapeL tapeR} ->
  (current : CurrentEndpointRenaming nameEq keyEq history tapeL tapeR tree) ->
  (scans : L3R22PairedNativeScan nameEq history Z emptyRegistrationIndex tapeL (leftFinalIndex tree)
    Z emptyRegistrationIndex tapeR (rightFinalIndex tree) [] []) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (eventL, eventR : RegistrationEvent name key world error value) ->
  Elem eventL (leftEvents scans) -> Elem eventR (rightEvents scans) ->
  RegistrationEventMatch history eventL eventR ->
  lookupCurrentGeneration @{nameEq} (eventChild eventL) (leftFinalGenerations tree) = Just (eventChildGeneration eventL) ->
  lookupCurrentGeneration @{nameEq} (eventChild eventR) (rightFinalGenerations tree) = Just (eventChildGeneration eventR) ->
  (renameForward (currentNameBijection current) (eventParent eventL) = eventParent eventR,
   renameBackward (currentNameBijection current) (eventParent eventR) = eventParent eventL)
l3r39MatchedBirthParentCoordinates current scans alignedL alignedR eventL eventR memberL memberR matched liveL liveR =
  case l3r39FrameRetainedBirthParent (nativeLeft scans) alignedL
    (l3r22LocateRetainedCut (nativeLeft scans) eventL memberL) liveL (leftMatchedActivation matched) (leftActivationPresent matched) of
      (cellL ** (readL, _, ownsL, parentL)) =>
        case l3r39FrameRetainedBirthParent (nativeRight scans) alignedR
          (l3r22LocateRetainedCut (nativeRight scans) eventR memberR) liveR (rightMatchedActivation matched) (rightActivationPresent matched) of
            (_ ** (_, _, _, parentR)) => case l3r23NativeGenerationProjection (nativeRight scans) of
              (_ ** scanned) => case l3r39ParentCoordinateEquivalence current scanned
                (eventChild eventL) (eventParent eventL) (eventParent eventR) cellL readL ownsL
                (activationParentGeneration (leftMatchedActivation matched))
                (activationParentGeneration (rightMatchedActivation matched)) parentL parentR of
                  (toRaw, _, _) => toRaw (matchedParentGeneration matched)
