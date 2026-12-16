module DGamma.CP5L3R67RetireAtSelectedStamps

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37BilateralControls
import DGamma.CP5L3R43RetireAtStamp
import DGamma.CP5L3R67StampRetire
import DGamma.CP5L3R67UnstampRetire
import Decidable.Equality

%default total
%unbound_implicits off

||| Existence transfers at two exact historical images. Only the Retire
||| inputs to the two selectors are used; no Remove occurrence is queried.
public export
0 l3r67RetireAtSelectedStamps :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {history : RegistrationGenerationBijection name} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  L3R37BilateralControls nameEq tapeL tapeR history ->
  (stampL, stampR : RegistrationGeneration name) ->
  generationForward history stampL = stampR ->
  ( L3R43RetireAtStamp nameEq tapeL stampL -> L3R43RetireAtStamp nameEq tapeR stampR,
    L3R43RetireAtStamp nameEq tapeR stampR -> L3R43RetireAtStamp nameEq tapeL stampL )
l3r67RetireAtSelectedStamps {history} controls stampL stampR image = (forward, backward)
  where
    0 forward : L3R43RetireAtStamp nameEq tapeL stampL -> L3R43RetireAtStamp nameEq tapeR stampR
    forward retire = case l3r67StampRetire retire of
      (source ** (isRetire, atStamp)) => case controlToRight controls source of
        (target ** (sameKind, targetStamp)) => l3r67UnstampRetire target (trans sameKind isRetire)
          (trans (sym targetStamp) (trans (cong (generationForward history) atStamp) image))

    0 backward : L3R43RetireAtStamp nameEq tapeR stampR -> L3R43RetireAtStamp nameEq tapeL stampL
    backward retire = case l3r67StampRetire retire of
      (source ** (isRetire, atStamp)) => case controlToLeft controls source of
        (target ** (sameKind, targetStamp)) => l3r67UnstampRetire target (trans sameKind isRetire)
          (trans (sym targetStamp) (trans (cong (generationBackward history) (trans atStamp (sym image)))
            (generationLeftInverse history stampL)))
