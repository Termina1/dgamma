module DGamma.CP5L3R25ResidentRetainedProvenance

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ExtendLiveScan
import DGamma.CP5L3R22ParentOpening
import DGamma.CP5L3R22ReadLivePrefix
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R23DropGenerationPrefix
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R25FrameParentAtBirth
import DGamma.CP5L3R25FrameRetainedSuffix
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Begin at the actual matched opening and accepted child's insertion. The
||| endpoint cell keeps this birth's exact component and parent, and the
||| historical activation's parent stamp is genuinely current there too.
public export
0 l3r25ResidentRetainedProvenance :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  {event : RegistrationEvent name key world error value} ->
  {activation : RegistrationActivation name} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex whole finalIndex events ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  (cut : L3R22RetainedCut nameEq whole event) ->
  L3R22ParentOpening nameEq (eventParent event) activation whole
    (MoreTransitions (birthEdge cut) (postBirthTape cut)) (birthIndex cut) ->
  lookupCurrentGeneration @{nameEq} (eventChild event) (indexedLiveGenerations finalIndex) = Just (eventChildGeneration event) ->
  (cell : Fiber name key value world error **
    ( lookupFiber @{nameEq} (eventChild event) (registry finalState) = Just cell,
      fiberComponent cell = eventComponent event, fiberParent cell = ChildOf (eventParent event),
      lookupCurrentGeneration @{nameEq} (eventParent event) (indexedLiveGenerations finalIndex) =
        Just (activationParentGeneration activation) ))
l3r25ResidentRetainedProvenance {name} {key} {world} {error} {value} {nameEq} {keyEq} {finalIndex} {event} {activation}
  scan aligned cut opening finalFound =
    case l3r22ReadLivePrefix (retainedPrefix cut) of
      (prior ** (split, _, beforeScan)) =>
        case alignedAppendSplit prior (MoreTransitions (birthEdge cut) (postBirthTape cut))
          (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned) of
          (priorAligned, suffixAligned) =>
            case l3r25FrameParentAtBirth prior beforeScan priorAligned suffixAligned
              (eventChild event) (eventParent event) (eventComponent event) (birthAction cut)
              (activationParentGeneration activation) (stampAtCut opening) of
              (freshFound, parentFound) =>
                case l3r22ExtendLiveScan prior beforeScan (birthEdge cut) (postBirthTape cut) of
                  (extended ** (appended, _, afterScan)) => case l3r23NativeGenerationProjection scan of
                    (last ** fullScan) => l3r25FrameRetainedSuffix
                      (eventChild event) (eventParent event) (eventChildGeneration event) (activationParentGeneration activation)
                      aligned extended (trans appended split) afterScan
                      (l3r23DropGenerationPrefix afterScan (replace {p = \tape => GenerationTraceScan nameEq Z [] tape last
                        (indexedLiveGenerations finalIndex)} (sym (trans appended split)) fullScan))
                      (olderThanCut cut) finalFound parentFound
                      (freshFiber (eventComponent event) (ChildOf (eventParent event))) freshFound Refl
  where
    0 olderThanCut : (here : L3R22RetainedCut nameEq whole event) ->
      LT (generationBirthOrdinal (eventChildGeneration event)) (S (birthOrdinal here))
    olderThanCut (MkL3R22RetainedCut site (MkRegistrationIndexState _ _ _ _) _ _ _ _ _ _ indexed _) =
      replace {p = \birth => LT birth (S site)}
        (sym (cong (\desc => generationBirthOrdinal (eventChildGeneration desc)) indexed)) reflexive
