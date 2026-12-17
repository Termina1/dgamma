module DGamma.CP5L3R17LiveTailFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R17SameResidentStep
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose the one-edge frame on the literal checked suffix. Initial
||| residence and each target lookup are needed; terminal presence alone
||| cannot transport static data across a removal and re-insertion.
public export
0 l3r17LiveTailFrame :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} -> {tape : Transitions first end} ->
  (selected : Nat) -> L3R7CheckedWord nameEq keyEq word tape ->
  L3R17LiveTail nameEq selected tape ->
  (prior : Fiber Nat Void (const Unit) Unit Void) ->
  lookupFiber @{nameEq} selected (registry first) = Just prior ->
  (finalCell : Fiber Nat Void (const Unit) Unit Void **
    ( lookupFiber @{nameEq} selected (registry end) = Just finalCell,
      fiberComponent finalCell = fiberComponent prior,
      fiberParent finalCell = fiberParent prior ))
l3r17LiveTailFrame selected L3R7CheckedEnd L3R17LiveEnd prior found = (prior ** (found, Refl, Refl))
l3r17LiveTailFrame {nameEq} {keyEq} {first} selected
  (L3R7CheckedNext {middle} action tag checked _ _ nativeTail)
  (L3R17LiveStep _ _ next nextFound presentLater) prior priorFound =
  case l3r17SameResidentStep nameEq selected (actionOwner action) (registry first) (registry middle)
    (systemRegistryUpdate (applyActionLocalUpdate nameEq keyEq action first middle tag
      (checkedActionProjects nameEq keyEq action first middle tag checked)))
    prior next priorFound nextFound of
      (stepComponent, stepParent) =>
        case l3r17LiveTailFrame selected nativeTail presentLater next nextFound of
          (finalCell ** (found, component, parent)) =>
            (finalCell ** (found, trans component stepComponent, trans parent stepParent))
