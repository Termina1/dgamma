module DGamma.CP5L3R39ClosingParentCriterion

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R39ClosingParentCase
import DGamma.CP5L3R39FrameClosingBirthParent
import DGamma.CP5L3R39ParentCoordinateEquivalence
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the criterion, not the historical equation. Each of the two
||| activation stamps comes from its own actual discarded birth.
public export
0 l3r39ClosingParentCriterion :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {history : RegistrationGenerationBijection name} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {tree : RegistrationCorrespondenceByGeneration nameEq history tapeL tapeR} ->
  {childL, parentL, childR, parentR : name} ->
  {componentL, componentR : Component key value world error} -> {siteL, siteR : Nat} ->
  (current : CurrentEndpointRenaming nameEq keyEq history tapeL tapeR tree) ->
  L3R22PairedNativeScan nameEq history Z emptyRegistrationIndex tapeL (leftFinalIndex tree)
    Z emptyRegistrationIndex tapeR (rightFinalIndex tree) [] [] ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  L3R23ClosingCut nameEq tapeL childL parentL componentL siteL ->
  L3R23ClosingCut nameEq tapeR childR parentR componentR siteR ->
  lookupCurrentGeneration @{nameEq} childL (leftFinalGenerations tree) = Just (MkRegistrationGeneration childL siteL) ->
  lookupCurrentGeneration @{nameEq} childR (rightFinalGenerations tree) = Just (MkRegistrationGeneration childR siteR) ->
  L3R39ClosingParentCase nameEq history (currentNameBijection current) tapeL tapeR
    childL parentL childR parentR componentL componentR siteL siteR
l3r39ClosingParentCriterion {childL} {parentL} {parentR} current scans alignedL alignedR cutL cutR liveL liveR =
  case l3r39FrameClosingBirthParent (nativeLeft scans) alignedL cutL liveL of
    (cellL ** (readL, _, ownsL, parentAtL)) => case l3r39FrameClosingBirthParent (nativeRight scans) alignedR cutR liveR of
      (_ ** (_, _, _, parentAtR)) => case l3r23NativeGenerationProjection (nativeRight scans) of
        (_ ** scanned) => case l3r39ParentCoordinateEquivalence current scanned childL parentL parentR cellL readL ownsL
          (activationParentGeneration (deletedActivation (closureAtBirth cutL)))
          (activationParentGeneration (deletedActivation (closureAtBirth cutR))) parentAtL parentAtR of
            (toRaw, fromForward, fromBackward) => MkL3R39ClosingParentCase cutL cutR toRaw fromForward fromBackward
