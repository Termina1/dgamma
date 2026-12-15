module DGamma.CP5L3R43ParentFrameAtNativeBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R23PhysicalClassification
import DGamma.CP5L3R39BirthActivationStamp
import DGamma.CP5L3R39ClassifyExactBirth
import DGamma.CP5L3R43ParentAtBirth
import DGamma.CP5L3R43ParentFrameAtCut
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Both actual classifications give a parent stamp at the original child
||| birth. Framing that read past the birth does not require the parent
||| activation to survive: the resident child prevents removing its parent.
public export
0 l3r43ParentFrameAtNativeBirth :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {finalIndex : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  {child, parent : name} -> {component : Component key value world error} ->
  (scanned : O20NativeActivationScan nameEq Z emptyRegistrationIndex tape finalIndex events) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (birth : LocatedGeneratedRegistration child parent component tape) ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations finalIndex) = Just (registrationGeneration birth) ->
  (readback : L3R43ParentAtBirth nameEq birth ** cell : Fiber name key value world error **
    (lookupFiber @{nameEq} child (registry end) = Just cell, fiberParent cell = ChildOf parent,
     lookupCurrentGeneration @{nameEq} parent (indexedLiveGenerations finalIndex) = Just (parentBirthStamp readback)))
l3r43ParentFrameAtNativeBirth {name} {key} {world} {error} {value} {nameEq} {end} {tape} {finalIndex}
    {child} {parent} {component} scanned aligned birth current =
  case l3r39ClassifyExactBirth scanned birth of
    Right cut => l3r43ParentFrameAtCut birth (closingBirthEdge cut) (postClosingBirth cut) (closingBirthAction cut)
      (closingPrefix cut) scanned aligned current (activationParentGeneration (deletedActivation (closureAtBirth cut)))
      (l3r39BirthActivationStamp aligned (closingPrefix cut) child parent component (deletedActivation (closureAtBirth cut))
        (deletedActivationPresent (closureAtBirth cut)))
    Left (event ** (member, childExact, parentExact, componentExact, stampExact)) =>
      retainedFrame event childExact parentExact componentExact stampExact (l3r22LocateRetainedCut scanned event member)
  where
    0 retainedFrame :
      (event : RegistrationEvent name key world error value) ->
      eventChild event = child -> eventParent event = parent -> eventComponent event = component ->
      eventChildGeneration event = registrationGeneration birth -> L3R22RetainedCut nameEq tape event ->
      (readback : L3R43ParentAtBirth nameEq birth ** cell : Fiber name key value world error **
        (lookupFiber @{nameEq} child (registry end) = Just cell, fiberParent cell = ChildOf parent,
         lookupCurrentGeneration @{nameEq} parent (indexedLiveGenerations finalIndex) = Just (parentBirthStamp readback)))
    retainedFrame (MkRegistrationEvent _ _ _ _ _ _) Refl Refl Refl stampExact
      (MkL3R22RetainedCut site index@(MkRegistrationIndexState _ _ _ _) _ _ edge rest priorIndex action indexed survives) =
        l3r43ParentFrameAtCut {index} birth edge rest action
          (replace {p = \at => L3R22IndexPrefix nameEq tape (MoreTransitions edge rest) at index}
            (cong generationBirthOrdinal (trans (sym (cong eventChildGeneration indexed)) stampExact)) priorIndex)
          scanned aligned current (activationParentGeneration (survivingActivation survives))
          (l3r39BirthActivationStamp aligned priorIndex child parent component (survivingActivation survives)
            (trans (sym (cong eventParentActivation indexed)) (survivingActivationPresent survives)))
