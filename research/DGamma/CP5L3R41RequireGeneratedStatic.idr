module DGamma.CP5L3R41RequireGeneratedStatic

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R27OrdinaryStaticFields
import DGamma.CP5L3R37FinalNativeBirth
import DGamma.CP5L3R39ClosingParentCase
import DGamma.CP5L3R40NativeRetireCriterion
import DGamma.CP5L3R40RetireAtStamp
import DGamma.CP5L3R41GeneratedStaticCriterion
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity worker after the caller has recovered the actual current
||| birth coordinates from the ordinary endpoint. It uses the actual
||| observed parent relation and bit only to derive historical premises.
public export
0 l3r41RequireGeneratedStatic :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  {actorL, actorR, parentL, parentR : name} -> {component : Component key value world error} ->
  (birthL : LocatedGeneratedRegistration actorL parentL component tapeL) ->
  (birthR : LocatedGeneratedRegistration actorR parentR component tapeR) ->
  lookupCurrentGeneration @{nameEq} actorL (leftFinalGenerations (generatedRegistrationTree inputs)) = Just (registrationGeneration birthL) ->
  lookupCurrentGeneration @{nameEq} actorR (rightFinalGenerations (generatedRegistrationTree inputs)) = Just (registrationGeneration birthR) ->
  generationForward (generatedGenerationBijection inputs) (registrationGeneration birthL) = registrationGeneration birthR ->
  (cellL : Fiber name key value world error) -> lookupFiber @{nameEq} actorL (registry endL) = Just cellL ->
  (cellR : Fiber name key value world error) -> lookupFiber @{nameEq} actorR (registry endR) = Just cellR ->
  FiberRelatedBy (currentNameBijection (endpointRenaming inputs)) cellL cellR ->
  L3R41GeneratedStaticCriterion inputs actorL actorR
l3r41RequireGeneratedStatic {name} {key} {world} {error} {value} {parentL} {parentR} {component}
    inputs alignedL alignedR birthL birthR atL atR image cellL foundL cellR foundR related =
  case l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)) of
    scans => case (l3r23NativeGenerationProjection (nativeLeft scans), l3r23NativeGenerationProjection (nativeRight scans)) of
      ((_ ** scanL), (_ ** scanR)) => case l3r37FinalNativeBirth scanL alignedL birthL atL of
        (nativeL ** (readL, _, ownedL)) => case l3r37FinalNativeBirth scanR alignedR birthR atR of
          (nativeR ** (readR, _, ownedR)) => case fst (l3r40NativeRetireCriterion (generatedGenerationBijection inputs)
            scanL scanR alignedL alignedR birthL birthR atL atR image cellL foundL cellR foundR) (bit related) of
              (toR, toL) => MkL3R41GeneratedStaticCriterion component parentL parentR birthL birthR atL atR image
                (\closing => closingParentNecessaryForward closing
                  (readImage (trans (cong fiberParent (justInjective (trans (sym foundL) readL))) ownedL)
                    (trans (cong fiberParent (justInjective (trans (sym foundR) readR))) ownedR)
                    (snd (l3r27OrdinaryStaticFields related)))) toR toL
  where
    0 readImage : {actualL, actualR : Parent name} ->
      actualL = ChildOf parentL -> actualR = ChildOf parentR ->
      ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) actualL actualR ->
      renameForward (currentNameBijection (endpointRenaming inputs)) parentL = parentR
    readImage Refl Refl (ChildrenRelated exact) = exact

    0 bit : {leftCell, rightCell : Fiber name key value world error} ->
      FiberRelatedBy (currentNameBijection (endpointRenaming inputs)) leftCell rightCell -> retired leftCell = retired rightCell
    bit (RenamedFibers _ _ _ _ _ _ _ _ _ same _) = same
