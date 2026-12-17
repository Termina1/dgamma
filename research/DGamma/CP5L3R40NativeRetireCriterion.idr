module DGamma.CP5L3R40NativeRetireCriterion

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R36RetirementAtOriginal
import DGamma.CP5L3R37ReadRetirementAtNativeBirth
import DGamma.CP5L3R40RetireAtStamp
import DGamma.CP5L3R40RetireCriterion
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native instantiation of the exact bit criterion. Actual current births
||| and lookups suffice: the components and parents need not match here,
||| and neither input correspondence nor endpoint equivalence is required.
public export
0 l3r40NativeRetireCriterion :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {lastL, lastR : Nat} -> {liveL, liveR : GenerationEnvironment name} ->
  {childL, parentL, childR, parentR : name} -> {componentL, componentR : Component key value world error} ->
  (history : RegistrationGenerationBijection name) ->
  GenerationTraceScan nameEq Z [] tapeL lastL liveL -> GenerationTraceScan nameEq Z [] tapeR lastR liveR ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (birthL : LocatedGeneratedRegistration childL parentL componentL tapeL) ->
  (birthR : LocatedGeneratedRegistration childR parentR componentR tapeR) ->
  lookupCurrentGeneration @{nameEq} childL liveL = Just (registrationGeneration birthL) ->
  lookupCurrentGeneration @{nameEq} childR liveR = Just (registrationGeneration birthR) ->
  generationForward history (registrationGeneration birthL) = registrationGeneration birthR ->
  (cellL : Fiber name key value world error) -> lookupFiber @{nameEq} childL (registry endL) = Just cellL ->
  (cellR : Fiber name key value world error) -> lookupFiber @{nameEq} childR (registry endR) = Just cellR ->
  ( retired cellL = retired cellR ->
    ( L3R40RetireAtStamp nameEq tapeL (registrationGeneration birthL) ->
      L3R40RetireAtStamp nameEq tapeR (generationForward history (registrationGeneration birthL)),
      L3R40RetireAtStamp nameEq tapeR (generationForward history (registrationGeneration birthL)) ->
      L3R40RetireAtStamp nameEq tapeL (registrationGeneration birthL) ),
    ( L3R40RetireAtStamp nameEq tapeL (registrationGeneration birthL) ->
      L3R40RetireAtStamp nameEq tapeR (generationForward history (registrationGeneration birthL)) ) ->
    ( L3R40RetireAtStamp nameEq tapeR (generationForward history (registrationGeneration birthL)) ->
      L3R40RetireAtStamp nameEq tapeL (registrationGeneration birthL) ) ->
    retired cellL = retired cellR )
l3r40NativeRetireCriterion {nameEq} {keyEq} {tapeR} {liveR} {childR}
    history scanL scanR alignedL alignedR birthL birthR atL atR image cellL foundL cellR foundR =
  l3r40RetireCriterion history
    (l3r37ReadRetirementAtNativeBirth scanL alignedL birthL atL cellL foundL)
    (replace {p = \stamp => L3R36RetirementAtOriginal nameEq keyEq tapeR liveR childR stamp cellR}
      (sym image) (l3r37ReadRetirementAtNativeBirth scanR alignedR birthR atR cellR foundR))
