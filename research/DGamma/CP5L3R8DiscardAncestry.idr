module DGamma.CP5L3R8DiscardAncestry

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R8DiscardCut
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Synchronized descent in two physical birth orders, NOT a correspondence
||| of discard events. Only the terminal test has root/retained-birth
||| authority. Intermediate generation comparisons test the supplied map
||| directly; even a Yes does not say the intermediate components match.
public export
data L3R8DiscardAncestry :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  (left : Transitions leftFirst leftEnd) -> (right : Transitions rightFirst rightEnd) ->
  (mapping : RegistrationGenerationBijection name) ->
  (stampL, stampR : RegistrationGeneration name) -> Type where
  L3R8ReachedBirthComparison :
    {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
    {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
    {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
    {mapping : RegistrationGenerationBijection name} -> {stampL, stampR : RegistrationGeneration name} ->
    (cutL : L3R8DiscardCut name key world error value nameEq left stampL) ->
    (cutR : L3R8DiscardCut name key world error value nameEq right stampR) ->
    Either
      (Not (generationForward mapping (activationParentGeneration (discardActivation (cutOrigin cutL))) =
        activationParentGeneration (discardActivation (cutOrigin cutR))))
      ( generationForward mapping (activationParentGeneration (discardActivation (cutOrigin cutL))) =
          activationParentGeneration (discardActivation (cutOrigin cutR)),
        currentBirthComponent (discardParentBirth (cutOrigin cutL)) =
          currentBirthComponent (discardParentBirth (cutOrigin cutR))) ->
    L3R8DiscardAncestry name key world error value nameEq left right mapping stampL stampR
  L3R8DescendBothDiscards :
    {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
    {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
    {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
    {mapping : RegistrationGenerationBijection name} -> {stampL, stampR : RegistrationGeneration name} ->
    (cutL : L3R8DiscardCut name key world error value nameEq left stampL) ->
    (cutR : L3R8DiscardCut name key world error value nameEq right stampR) ->
    Dec (generationForward mapping (activationParentGeneration (discardActivation (cutOrigin cutL))) =
      activationParentGeneration (discardActivation (cutOrigin cutR))) ->
    L3R8DiscardAncestry name key world error value nameEq left right mapping
      (activationParentGeneration (discardActivation (cutOrigin cutL)))
      (activationParentGeneration (discardActivation (cutOrigin cutR))) ->
    L3R8DiscardAncestry name key world error value nameEq left right mapping stampL stampR
