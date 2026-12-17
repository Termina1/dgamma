module DGamma.CP5L3R22OpenMatchedCuts

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ParentOpening
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22SurvivingBegin
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Supply both marker packets for the matched events at their authentic
||| roots of scanning. Match and retention read the SAME stored activation
||| on each side; this does not compare the two ordinal coordinates.
public export
0 l3r22OpenMatchedCuts :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {leftEnd, rightEnd : RegistrationIndexState name} ->
  {eventsL, eventsR : List (RegistrationEvent name key world error value)} ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex left leftEnd eventsL ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex right rightEnd eventsR ->
  (eventL, eventR : RegistrationEvent name key world error value) ->
  Elem eventL eventsL -> Elem eventR eventsR -> RegistrationEventMatch mapping eventL eventR ->
  L3R22SurvivingMatch nameEq mapping left right eventL eventR
l3r22OpenMatchedCuts {nameEq} {left} {right} alignedL alignedR scanL scanR eventL eventR inL inR matched =
  case l3r22SurvivingBegin alignedL scanL eventL inL of
    (cutL ** markerL) => case l3r22SurvivingBegin alignedR scanR eventR inR of
      (cutR ** markerR) => MkL3R22SurvivingMatch cutL cutR matched
        (replace {p = \activation => L3R22ParentOpening nameEq (eventParent eventL) activation left
          (MoreTransitions (birthEdge cutL) (postBirthTape cutL)) (birthIndex cutL)}
          (justInjective (trans (sym (survivingActivationPresent (retainedAtCut cutL))) (leftActivationPresent matched))) markerL)
        (replace {p = \activation => L3R22ParentOpening nameEq (eventParent eventR) activation right
          (MoreTransitions (birthEdge cutR) (postBirthTape cutR)) (birthIndex cutR)}
          (justInjective (trans (sym (survivingActivationPresent (retainedAtCut cutR))) (rightActivationPresent matched))) markerR)
