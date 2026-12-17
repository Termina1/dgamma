module DGamma.CP5L3R43ParentFrameAtCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R39FrameBirthParent
import DGamma.CP5L3R43ParentAtBirth
import DGamma.CP5L3R43ParentReadAtIndex
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the pre-birth read, and separately frame its stamp to the
||| endpoint using the still-current child. No endpoint equality is input.
public export
0 l3r43ParentFrameAtCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, before, born, end : SystemState name key value world error} ->
  {tape : Transitions initial end} -> {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} -> {index : RegistrationIndexState name} ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration child parent component tape) ->
  (edge : Transition before born) -> (rest : Transitions born end) ->
  transitionAction edge = OInsert child (ChildOf parent) component ->
  L3R22IndexPrefix nameEq tape (MoreTransitions edge rest) (registrationOrdinal birth) index ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex tape finalIndex events ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations finalIndex) = Just (registrationGeneration birth) ->
  (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} parent (indexedLiveGenerations index) = Just stamp ->
  (readback : L3R43ParentAtBirth nameEq birth ** cell : Fiber name key value world error **
    (lookupFiber @{nameEq} child (registry end) = Just cell, fiberParent cell = ChildOf parent,
     lookupCurrentGeneration @{nameEq} parent (indexedLiveGenerations finalIndex) = Just (parentBirthStamp readback)))
l3r43ParentFrameAtCut {nameEq} {parent} {finalIndex} birth edge rest action priorIndex scanned aligned childCurrent stamp source =
  case l3r23NativeGenerationProjection scanned of
    (_ ** full) => case l3r43ParentReadAtIndex birth full priorIndex stamp source of
      (readback ** exact) => case l3r39FrameBirthParent edge rest action priorIndex scanned aligned childCurrent stamp source of
        (cell ** (found, _, owned, finalStamp)) => (readback ** cell ** (found, owned, trans finalStamp (cong Just (sym exact))))
