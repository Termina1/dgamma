module DGamma.CP5L3R39FrameRetainedBirthParent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R39BirthActivationStamp
import DGamma.CP5L3R39FrameBirthParent
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The retained case uses the same cut transport as the discarded case.
||| The activation may be read from either side of the consumed event match.
public export
0 l3r39FrameRetainedBirthParent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, end : SystemState name key value world error} ->
  {tape : Transitions initial end} -> {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  {event : RegistrationEvent name key world error value} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex tape finalIndex events ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  L3R22RetainedCut nameEq tape event ->
  lookupCurrentGeneration @{nameEq} (eventChild event) (indexedLiveGenerations finalIndex) = Just (eventChildGeneration event) ->
  (activation : RegistrationActivation name) -> eventParentActivation event = Just activation ->
  (cell : Fiber name key value world error **
    (lookupFiber @{nameEq} (eventChild event) (registry end) = Just cell,
     fiberComponent cell = eventComponent event, fiberParent cell = ChildOf (eventParent event),
     lookupCurrentGeneration @{nameEq} (eventParent event) (indexedLiveGenerations finalIndex) =
       Just (activationParentGeneration activation)))
l3r39FrameRetainedBirthParent {event} scanned aligned
    (MkL3R22RetainedCut _ (MkRegistrationIndexState _ _ _ _) _ _ edge rest priorIndex shape indexed _)
    childCurrent activation active =
  l3r39FrameBirthParent edge rest shape priorIndex scanned aligned
    (trans childCurrent (cong (Just . eventChildGeneration) indexed)) (activationParentGeneration activation)
    (l3r39BirthActivationStamp aligned priorIndex (eventChild event) (eventParent event) (eventComponent event) activation (trans (sym (cong eventParentActivation indexed)) active))
