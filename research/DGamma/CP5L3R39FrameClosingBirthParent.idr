module DGamma.CP5L3R39FrameClosingBirthParent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R39BirthActivationStamp
import DGamma.CP5L3R39FrameBirthParent
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A discarded-but-current birth still pins its own activation's parent
||| generation to the endpoint, even across that parent's certified Unload.
public export
0 l3r39FrameClosingBirthParent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, end : SystemState name key value world error} ->
  {tape : Transitions initial end} -> {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  {child, parent : name} -> {component : Component key value world error} -> {site : Nat} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex tape finalIndex events ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (cut : L3R23ClosingCut nameEq tape child parent component site) ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations finalIndex) = Just (MkRegistrationGeneration child site) ->
  (cell : Fiber name key value world error **
    (lookupFiber @{nameEq} child (registry end) = Just cell,
     fiberComponent cell = component, fiberParent cell = ChildOf parent,
     lookupCurrentGeneration @{nameEq} parent (indexedLiveGenerations finalIndex) =
       Just (activationParentGeneration (deletedActivation (closureAtBirth cut)))))
l3r39FrameClosingBirthParent scanned aligned cut childCurrent =
  l3r39FrameBirthParent (closingBirthEdge cut) (postClosingBirth cut) (closingBirthAction cut) (closingPrefix cut)
    scanned aligned childCurrent (activationParentGeneration (deletedActivation (closureAtBirth cut)))
    (l3r39BirthActivationStamp aligned (closingPrefix cut) _ _ _
      (deletedActivation (closureAtBirth cut)) (deletedActivationPresent (closureAtBirth cut)))
