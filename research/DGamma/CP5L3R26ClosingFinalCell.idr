module DGamma.CP5L3R26ClosingFinalCell

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R17FreshAtCheckedInsert
import DGamma.CP5L3R22ExtendLiveScan
import DGamma.CP5L3R22ReadLivePrefix
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R23DropGenerationPrefix
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R26FrameStampedCell
import DGamma.CP5L3R26ReflectStampResidence
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Identify the first reflected cell with the actual checked Insert's
||| fresh result, then use the exact same stamp's post-birth path to frame
||| the component and ChildOf field at the queried final raw key.
public export
0 l3r26ClosingFinalCell :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex whole finalIndex events ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  {child, parent : name} -> {component : Component key value world error} -> {site : Nat} ->
  L3R23ClosingCut nameEq whole child parent component site ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations finalIndex) = Just (MkRegistrationGeneration child site) ->
  (finalCell : Fiber name key value world error **
    ( lookupFiber @{nameEq} child (registry finalState) = Just finalCell,
      fiberComponent finalCell = component, fiberParent finalCell = ChildOf parent ))
l3r26ClosingFinalCell {name} {key} {world} {error} {value} {nameEq} {keyEq} {finalIndex} {finalState}
  scanned aligned {child} {parent} {component} {site} cut finalFound =
    case l3r22ReadLivePrefix (closingPrefix cut) of
      (prior ** (split, _, beforeScan)) =>
        case alignedAppendSplit prior (MoreTransitions (closingBirthEdge cut) (postClosingBirth cut))
          (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned) of
            (_, birthAligned) =>
              case checkedBirth (closingBirthAction cut) birthAligned of
                (freshFound, afterAligned) =>
                  case l3r22ExtendLiveScan prior beforeScan (closingBirthEdge cut) (postClosingBirth cut) of
                    (extended ** (appended, _, afterScan)) => case l3r23NativeGenerationProjection scanned of
                      (last ** fullScan) => case l3r26FrameStampedCell afterAligned
                        (l3r26ReflectStampResidence child (MkRegistrationGeneration child site) aligned
                          extended (trans appended split) afterScan
                          (l3r23DropGenerationPrefix afterScan (replace {p = \tape => GenerationTraceScan nameEq Z [] tape last
                            (indexedLiveGenerations finalIndex)} (sym (trans appended split)) fullScan))
                          reflexive finalFound) of
                            (born ** (bornFound, (finalCell ** (readback, sameComponent, sameParent)))) =>
                              case justInjective (trans (sym bornFound) freshFound) of
                                Refl => (finalCell ** (readback, sameComponent, sameParent))
  where
    0 checkedBirth : {before, afterBirth : SystemState name key value world error} ->
      {edge : Transition before afterBirth} -> {tail : Transitions afterBirth finalState} ->
      transitionAction edge = OInsert child (ChildOf parent) component ->
      AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge tail) ->
      ( lookupFiber @{nameEq} child (registry afterBirth) = Just (freshFiber component (ChildOf parent)),
        AlignedTransitions name key world error value nameEq keyEq tail )
    checkedBirth {before} {afterBirth} shape (AlignedStep op tag checked _ alignedTail) =
      (snd (l3r17FreshAtCheckedInsert nameEq keyEq child (ChildOf parent) component before afterBirth tag
        (replace {p = \act => checkedApplyAction @{nameEq} @{keyEq} act before = Just (tag, afterBirth)} shape checked)),
        alignedTail)
