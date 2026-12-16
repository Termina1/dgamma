module DGamma.CP5L3R43PairedParentReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R39ClosingParentCase
import DGamma.CP5L3R39NativeBirthPairParents
import DGamma.CP5L3R39ParentCoordinateEquivalence
import DGamma.CP5L3R43ParentAtBirth
import DGamma.CP5L3R43ParentFrameAtNativeBirth
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce both actual birth reads. On the retained arm R39 derives the
||| raw parent equation, and both framed stamps convert it back to the
||| historical equation. Only the exact both-closing arm still needs input.
public export
0 l3r43PairedParentReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {history : RegistrationGenerationBijection name} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {tree : RegistrationCorrespondenceByGeneration nameEq history tapeL tapeR} ->
  {childL, parentL, childR, parentR : name} -> {componentL, componentR : Component key value world error} ->
  (current : CurrentEndpointRenaming nameEq keyEq history tapeL tapeR tree) ->
  (scans : L3R22PairedNativeScan nameEq history Z emptyRegistrationIndex tapeL (leftFinalIndex tree)
    Z emptyRegistrationIndex tapeR (rightFinalIndex tree) [] []) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (birthL : LocatedGeneratedRegistration childL parentL componentL tapeL) ->
  (birthR : LocatedGeneratedRegistration childR parentR componentR tapeR) ->
  lookupCurrentGeneration @{nameEq} childL (leftFinalGenerations tree) = Just (registrationGeneration birthL) ->
  lookupCurrentGeneration @{nameEq} childR (rightFinalGenerations tree) = Just (registrationGeneration birthR) ->
  generationForward history (registrationGeneration birthL) = registrationGeneration birthR ->
  (readL : L3R43ParentAtBirth nameEq birthL ** readR : L3R43ParentAtBirth nameEq birthR **
    Either (generationForward history (parentBirthStamp readL) = parentBirthStamp readR)
      (L3R39ClosingParentCase nameEq history (currentNameBijection current) tapeL tapeR
        childL parentL childR parentR componentL componentR (registrationOrdinal birthL) (registrationOrdinal birthR)))
l3r43PairedParentReadback {childL} {parentL} {parentR} current scans alignedL alignedR birthL birthR liveL liveR image =
  case l3r43ParentFrameAtNativeBirth (nativeLeft scans) alignedL birthL liveL of
    (readL ** cellL ** (foundL, ownedL, framedL)) =>
      case l3r43ParentFrameAtNativeBirth (nativeRight scans) alignedR birthR liveR of
        (readR ** _ ** (_, _, framedR)) =>
          case l3r39NativeBirthPairParents current scans alignedL alignedR birthL birthR liveL liveR image of
            Right closing => (readL ** readR ** Right closing)
            Left (rawForward, _) => case l3r23NativeGenerationProjection (nativeRight scans) of
              (_ ** scannedR) => case l3r39ParentCoordinateEquivalence current scannedR childL parentL parentR cellL foundL ownedL
                (parentBirthStamp readL) (parentBirthStamp readR) framedL framedR of
                  (_, toHistory, _) => (readL ** readR ** Left (toHistory rawForward))
