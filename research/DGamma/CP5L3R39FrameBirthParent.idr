module DGamma.CP5L3R39FrameBirthParent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ExtendLiveScan
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R22ReadLivePrefix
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

||| Follow a still-current child from its exact checked birth. The R25
||| suffix induction keeps the immutable ChildOf at each cut, preventing
||| the parent's leaf-only removal; a present parent cannot be reinserted.
||| No retention or no-Unload proof is needed for either generation.
public export
0 l3r39FrameBirthParent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, before, born, end : SystemState name key value world error} ->
  {tape : Transitions initial end} -> {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  {site : Nat} -> {index : RegistrationIndexState name} ->
  {child, parent : name} -> {component : Component key value world error} ->
  (edge : Transition before born) -> (rest : Transitions born end) ->
  transitionAction edge = OInsert child (ChildOf parent) component ->
  L3R22IndexPrefix nameEq tape (MoreTransitions edge rest) site index ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex tape finalIndex events ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations finalIndex) = Just (MkRegistrationGeneration child site) ->
  (parentStamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} parent (indexedLiveGenerations index) = Just parentStamp ->
  (cell : Fiber name key value world error **
    (lookupFiber @{nameEq} child (registry end) = Just cell,
     fiberComponent cell = component, fiberParent cell = ChildOf parent,
     lookupCurrentGeneration @{nameEq} parent (indexedLiveGenerations finalIndex) = Just parentStamp))
l3r39FrameBirthParent {name} {key} {world} {error} {value} {nameEq} {keyEq} {finalIndex} {site} {child} {parent} {component}
    edge rest shape priorIndex scanned aligned childCurrent parentStamp parentAtBirth =
  case l3r22ReadLivePrefix priorIndex of
    (prior ** (split, _, beforeScan)) =>
      case alignedAppendSplit prior (MoreTransitions edge rest)
        (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned) of
          (priorAligned, birthAligned) =>
            case l3r25FrameParentAtBirth prior beforeScan priorAligned birthAligned child parent component shape parentStamp parentAtBirth of
              (freshFound, parentAfter) =>
                case l3r22ExtendLiveScan prior beforeScan edge rest of
                  (extended ** (appended, _, afterScan)) => case l3r23NativeGenerationProjection scanned of
                    (last ** fullScan) => l3r25FrameRetainedSuffix child parent (MkRegistrationGeneration child site) parentStamp
                      aligned extended (trans appended split) afterScan
                      (l3r23DropGenerationPrefix afterScan (replace {p = \original => GenerationTraceScan nameEq Z [] original last
                        (indexedLiveGenerations finalIndex)} (sym (trans appended split)) fullScan))
                      reflexive childCurrent parentAfter (freshFiber component (ChildOf parent)) freshFound Refl
