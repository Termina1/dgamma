module DGamma.CP5L3R39NativeBirthPairParents

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22MatchDomains
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R23PhysicalClassification
import DGamma.CP5L3R25RetainedNotDiscarded
import DGamma.CP5L3R26ClosingCutDiscardMember
import DGamma.CP5L3R39ClassifyExactBirth
import DGamma.CP5L3R39ClosingParentCase
import DGamma.CP5L3R39ClosingParentCriterion
import DGamma.CP5L3R39MatchedBirthParentCoordinates
import DGamma.CP5L3R39RetainedStampUnique
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect exactly the two located births of current, historically paired
||| children. A mixed disposition would mark the very stamp of a retained
||| peer discarded. The only unresolved case is two closing births.
public export
0 l3r39NativeBirthPairParents :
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
  Either (renameForward (currentNameBijection current) parentL = parentR,
          renameBackward (currentNameBijection current) parentR = parentL)
    (L3R39ClosingParentCase nameEq history (currentNameBijection current) tapeL tapeR
      childL parentL childR parentR componentL componentR (registrationOrdinal birthL) (registrationOrdinal birthR))
l3r39NativeBirthPairParents {name} {key} {world} {error} {value} {nameEq} {history} {tree} {childL} {childR}
    current scans alignedL alignedR birthL birthR liveL liveR image =
  case (l3r39ClassifyExactBirth (nativeLeft scans) birthL, l3r39ClassifyExactBirth (nativeRight scans) birthR) of
    (Left (eventL ** (memberL, sameChildL, sameParentL, _, exactL)), Left (eventR ** (memberR, sameChildR, sameParentR, _, exactR))) =>
      case matchForward (domains scans) eventL (Right memberL) of
        (_ ** (Left empty, _)) => absurd empty
        (peer ** (Right memberPeer, matched)) =>
          case l3r39RetainedStampUnique (nativeRight scans) peer eventR memberPeer memberR (trans (imageStamp matched exactL) (sym exactR)) of
            Refl => case l3r39MatchedBirthParentCoordinates current scans alignedL alignedR eventL eventR memberL memberR matched
              (trans (cong (\owner => lookupCurrentGeneration @{nameEq} owner (leftFinalGenerations tree)) sameChildL)
                (trans liveL (cong Just (sym exactL))))
              (trans (cong (\owner => lookupCurrentGeneration @{nameEq} owner (rightFinalGenerations tree)) sameChildR)
                (trans liveR (cong Just (sym exactR)))) of
                  (forward, backward) => Left
                    (trans (cong (renameForward (currentNameBijection current)) (sym sameParentL)) (trans forward sameParentR),
                     trans (cong (renameBackward (currentNameBijection current)) (sym sameParentR)) (trans backward sameParentL))
    (Left (eventL ** (memberL, _, _, _, exactL)), Right closedR) =>
      case matchForward (domains scans) eventL (Right memberL) of
        (_ ** (Left empty, _)) => absurd empty
        (peer ** (Right memberPeer, matched)) => void
          (l3r25RetainedNotDiscarded (nativeRight scans) peer memberPeer
            (replace {p = \stamp => Elem stamp (rightDeletedGenerations tree)} (sym (imageStamp matched exactL))
              (l3r26ClosingCutDiscardMember (nativeRight scans) closedR)))
    (Right closedL, Left (eventR ** (memberR, _, _, _, exactR))) =>
      case matchBackward (domains scans) eventR (Right memberR) of
        (_ ** (Left empty, _)) => absurd empty
        (peer ** (Right memberPeer, matched)) => void
          (l3r25RetainedNotDiscarded (nativeLeft scans) peer memberPeer
            (replace {p = \stamp => Elem stamp (leftDeletedGenerations tree)} (sym (preimageStamp matched exactR))
              (l3r26ClosingCutDiscardMember (nativeLeft scans) closedL)))
    (Right closedL, Right closedR) => Right
      (l3r39ClosingParentCriterion current scans alignedL alignedR closedL closedR liveL liveR)
  where
    0 imageStamp : {a, b : RegistrationEvent name key world error value} ->
      RegistrationEventMatch history a b -> eventChildGeneration a = registrationGeneration birthL ->
      eventChildGeneration b = registrationGeneration birthR
    imageStamp matched exactL = trans (sym (matchedChildGeneration matched))
      (trans (cong (generationForward history) exactL) image)

    0 preimageStamp : {a, b : RegistrationEvent name key world error value} ->
      RegistrationEventMatch history a b -> eventChildGeneration b = registrationGeneration birthR ->
      eventChildGeneration a = registrationGeneration birthL
    preimageStamp {a} matched exactR = trans (sym (generationLeftInverse history (eventChildGeneration a)))
      (trans (cong (generationBackward history) (trans (matchedChildGeneration matched) (trans exactR (sym image))))
        (generationLeftInverse history (registrationGeneration birthL)))
