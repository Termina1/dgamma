module DGamma.CP5L3R43BothClosingEquation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R39ClosingParentCase
import DGamma.CP5L3R43ClosingStampExact
import DGamma.CP5L3R43ParentAtBirth
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On the two actual closing cuts, the old equation and the uniform
||| equation coincide. The R39 derived coordinate functions are not used.
public export
0 l3r43BothClosingEquation :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {history : RegistrationGenerationBijection name} -> {raw : NameBijection name} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {childL, parentL, childR, parentR : name} -> {componentL, componentR : Component key value world error} ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (birthL : LocatedGeneratedRegistration childL parentL componentL tapeL) ->
  (birthR : LocatedGeneratedRegistration childR parentR componentR tapeR) ->
  (readL : L3R43ParentAtBirth nameEq birthL) -> (readR : L3R43ParentAtBirth nameEq birthR) ->
  (closing : L3R39ClosingParentCase nameEq history raw tapeL tapeR
    childL parentL childR parentR componentL componentR (registrationOrdinal birthL) (registrationOrdinal birthR)) ->
  ( (generationForward history (activationParentGeneration (deletedActivation (closureAtBirth (closingL closing)))) =
       activationParentGeneration (deletedActivation (closureAtBirth (closingR closing))) ->
     generationForward history (parentBirthStamp readL) = parentBirthStamp readR),
    (generationForward history (parentBirthStamp readL) = parentBirthStamp readR ->
     generationForward history (activationParentGeneration (deletedActivation (closureAtBirth (closingL closing)))) =
       activationParentGeneration (deletedActivation (closureAtBirth (closingR closing)))) )
l3r43BothClosingEquation {history} alignedL alignedR birthL birthR readL readR closing =
  (\old => trans leftExact (trans old (sym rightExact)),
   \uniform => trans (sym leftExact) (trans uniform rightExact))
  where
    0 leftExact : generationForward history (parentBirthStamp readL) =
      generationForward history (activationParentGeneration (deletedActivation (closureAtBirth (closingL closing))))
    leftExact = cong (generationForward history) (l3r43ClosingStampExact alignedL birthL readL (closingL closing))

    0 rightExact : parentBirthStamp readR = activationParentGeneration (deletedActivation (closureAtBirth (closingR closing)))
    rightExact = l3r43ClosingStampExact alignedR birthR readR (closingR closing)
