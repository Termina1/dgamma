module DGamma.CP5L3R37ForgetA9

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R37BilateralControls
import DGamma.CP5L3R37FromA9Packet
import DGamma.CP5L3R37StampedControl
import DGamma.CP5L3R37ToA9Packet
import Decidable.Equality

%default total
%unbound_implicits off

||| Forget the ordering, ordinal inverse and multiplicity constraints of A9.
public export
0 l3r37ForgetA9 :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {history : RegistrationGenerationBijection name} ->
  GeneratedOrchestrationMatched name key world error value nameEq tapeL tapeR history ->
  L3R37BilateralControls nameEq tapeL tapeR history
l3r37ForgetA9 {nameEq} {tapeL} {tapeR} {history} old = MkL3R37BilateralControls forward backward
  where
    0 forward : (source : L3R37StampedControl nameEq tapeL) ->
      (target : L3R37StampedControl nameEq tapeR **
        (controlRemoval target = controlRemoval source,
         generationForward history (controlCurrent source) = controlCurrent target))
    forward source = case l3r37ToA9Packet source of
      (a ** (kindA, stampA)) => case l3r37FromA9Packet (generatedForward old a) of
        (b ** (kindB, stampB)) => (b **
          (trans kindB (trans (generatedForwardKind old a) kindA),
           trans (cong (generationForward history) (sym stampA))
             (trans (generatedForwardGeneration old a) (sym stampB))))

    0 backward : (source : L3R37StampedControl nameEq tapeR) ->
      (target : L3R37StampedControl nameEq tapeL **
        (controlRemoval target = controlRemoval source,
         generationBackward history (controlCurrent source) = controlCurrent target))
    backward source = case l3r37ToA9Packet source of
      (a ** (kindA, stampA)) => case l3r37FromA9Packet (generatedBackward old a) of
        (b ** (kindB, stampB)) => (b **
          (trans kindB (trans (generatedBackwardKind old a) kindA),
           trans (cong (generationBackward history) (sym stampA))
             (trans (generatedBackwardGeneration old a) (sym stampB))))
