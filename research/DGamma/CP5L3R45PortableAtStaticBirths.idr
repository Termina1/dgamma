module DGamma.CP5L3R45PortableAtStaticBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticCriterion
import DGamma.CP5L3R45StaticBirths
import DGamma.CP5L3R45StaticParentReads
import DGamma.CP5L3R45StaticRetireTransfers
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the unchanged portable criterion directly from the actual two
||| static cells and their native births. No full ordinary control relation
||| is used or manufactured.
public export
0 l3r45PortableAtStaticBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  {actorL, actorR : name} -> {cellL, cellR : Fiber name key value world error} ->
  L3R45StaticBirths inputs actorL actorR cellL cellR -> L3R43PortableStaticCriterion inputs actorL actorR
l3r45PortableAtStaticBirths inputs alignedL alignedR births =
  case l3r45StaticParentReads inputs alignedL alignedR births of
    (readL ** readR ** image) => case l3r45StaticRetireTransfers inputs alignedL alignedR births of
      (sendRight, sendLeft) => MkL3R43PortableStaticCriterion (fiberComponent cellL) (rawParentL births) (rawParentR births)
        (staticBirthL births) (staticBirthR births) (staticCurrentL births) (staticCurrentR births)
        (staticChildImage births) readL readR image sendRight sendLeft
