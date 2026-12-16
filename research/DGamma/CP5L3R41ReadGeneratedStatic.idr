module DGamma.CP5L3R41ReadGeneratedStatic

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R37FinalNativeBirth
import DGamma.CP5L3R39NativeParentReadback
import DGamma.CP5L3R39ParentQueryCriterion
import DGamma.CP5L3R39ReadNativeParents
import DGamma.CP5L3R40NativeRetireCriterion
import DGamma.CP5L3R41GeneratedStaticCriterion
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Sufficient for the static generated observations at both actual final
||| cells. Neither the cell lookups nor the bit or raw parent relation
||| are supplied. Lifecycle, tables and effects are not concluded.
public export
0 l3r41ReadGeneratedStatic :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  {actorL, actorR : name} -> L3R41GeneratedStaticCriterion inputs actorL actorR ->
  (cellL : Fiber name key value world error ** cellR : Fiber name key value world error **
    ( lookupFiber @{nameEq} actorL (registry endL) = Just cellL,
      lookupFiber @{nameEq} actorR (registry endR) = Just cellR,
      fiberComponent cellL = fiberComponent cellR,
      ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent cellL) (fiberParent cellR),
      retired cellL = retired cellR ))
l3r41ReadGeneratedStatic {name} {key} {world} {error} {value}
    inputs alignedL alignedR criterion =
  case l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)) of
    scans => case (l3r23NativeGenerationProjection (nativeLeft scans), l3r23NativeGenerationProjection (nativeRight scans)) of
      ((_ ** scanL), (_ ** scanR)) =>
        case l3r37FinalNativeBirth scanL alignedL (originalBirthL criterion) (currentBirthL criterion) of
          (cellL ** (foundL, compL, _)) => case l3r37FinalNativeBirth scanR alignedR (originalBirthR criterion) (currentBirthR criterion) of
            (cellR ** (foundR, compR, _)) => case l3r39ReadNativeParents (endpointRenaming inputs) scans alignedL alignedR
              (originalBirthL criterion) (originalBirthR criterion) (currentBirthL criterion) (currentBirthR criterion)
              (mappedChildBirth criterion) of
                native => (cellL ** cellR ** (foundL, foundR, trans compL (sym compR),
                  reindex (cong fiberParent (justInjective (trans (sym (finalReadL native)) foundL)))
                    (cong fiberParent (justInjective (trans (sym (finalReadR native)) foundR)))
                    (case l3r39ParentQueryCriterion native of
                      Left retained => retained
                      Right (closing ** (fromHistory, _)) => fromHistory (closingParentStamps criterion closing)),
                  snd (l3r40NativeRetireCriterion (generatedGenerationBijection inputs) scanL scanR alignedL alignedR
                    (originalBirthL criterion) (originalBirthR criterion) (currentBirthL criterion) (currentBirthR criterion)
                    (mappedChildBirth criterion) cellL foundL cellR foundR) (retireToRight criterion) (retireToLeft criterion)))
  where
    0 reindex : {nativeL, actualL, nativeR, actualR : Parent name} ->
      nativeL = actualL -> nativeR = actualR ->
      ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) nativeL nativeR ->
      ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) actualL actualR
    reindex Refl Refl relation = relation
