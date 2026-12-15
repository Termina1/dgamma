module DGamma.CP5L3R39ReadNativeParents

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R37FinalNativeBirth
import DGamma.CP5L3R39NativeBirthPairParents
import DGamma.CP5L3R39NativeParentReadback
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the retained raw parent equation to ParentRelatedBy at the cells
||| read from the exact births. The both-closing arm still has no equation.
public export
0 l3r39ReadNativeParents :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {history : RegistrationGenerationBijection name} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {tree : RegistrationCorrespondenceByGeneration nameEq history tapeL tapeR} ->
  {childL, parentL, childR, parentR : name} -> {componentL, componentR : Component key value world error} ->
  (current : CurrentEndpointRenaming nameEq keyEq history tapeL tapeR tree) ->
  L3R22PairedNativeScan nameEq history Z emptyRegistrationIndex tapeL (leftFinalIndex tree)
    Z emptyRegistrationIndex tapeR (rightFinalIndex tree) [] [] ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (birthL : LocatedGeneratedRegistration childL parentL componentL tapeL) ->
  (birthR : LocatedGeneratedRegistration childR parentR componentR tapeR) ->
  lookupCurrentGeneration @{nameEq} childL (leftFinalGenerations tree) = Just (registrationGeneration birthL) ->
  lookupCurrentGeneration @{nameEq} childR (rightFinalGenerations tree) = Just (registrationGeneration birthR) ->
  generationForward history (registrationGeneration birthL) = registrationGeneration birthR ->
  L3R39NativeParentReadback nameEq history (currentNameBijection current) birthL birthR
l3r39ReadNativeParents {parentR} current scans alignedL alignedR birthL birthR liveL liveR image =
  case (l3r23NativeGenerationProjection (nativeLeft scans), l3r23NativeGenerationProjection (nativeRight scans)) of
    ((_ ** scanL), (_ ** scanR)) => case l3r37FinalNativeBirth scanL alignedL birthL liveL of
      (cellL ** (readL, _, ownedL)) => case l3r37FinalNativeBirth scanR alignedR birthR liveR of
        (cellR ** (readR, _, ownedR)) =>
          MkL3R39NativeParentReadback cellL cellR readL readR ownedL ownedR
            (case l3r39NativeBirthPairParents current scans alignedL alignedR birthL birthR liveL liveR image of
              Left (forward, _) => Left (replace {p = \rightParent => ParentRelatedBy (currentNameBijection current) (fiberParent cellL) rightParent}
                (sym ownedR) (replace {p = \leftParent => ParentRelatedBy (currentNameBijection current) leftParent (ChildOf parentR)}
                  (sym ownedL) (ChildrenRelated forward)))
              Right closing => Right closing)
