module DGamma.CP5L3R42OriginalRootSlots

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R42FoldRootSlots
import DGamma.CP5L3R42FoldRootSound
import DGamma.CP5L3R42ForgetRootSlot
import DGamma.CP5L3R42RootBirthSlot
import DGamma.CP5L3R42RootProjection
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The current external slot from the start of the actual originals, with
||| no name-uniqueness premise or caller-supplied initial slot information.
public export
0 l3r42OriginalRootSlots :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (spine : SameExternalOrchestration nameEq tapeL tapeR) -> (selected : name) ->
  bindings (registry initial) = [] ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry endL)) =
     l3r42ForgetRootSlot (l3r42FoldRootSlots nameEq spine selected Z Z Z Nothing),
   l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry endR)) =
     l3r42ForgetRootSlot (l3r42FoldRootSlots nameEq spine selected Z Z Z Nothing))
l3r42OriginalRootSlots {nameEq} {initial} spine selected empty alignedL alignedR =
  l3r42FoldRootSound spine selected Z Z Z Nothing alignedL alignedR
    (cong l3r42RootProjection (lookupFiberEmptyRegistry nameEq selected initial empty))
    (cong l3r42RootProjection (lookupFiberEmptyRegistry nameEq selected initial empty))
