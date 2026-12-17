module DGamma.R259LicensedStepReadback

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259StepAdvance
import DGamma.R259RootCrossing
import DGamma.R259HeadLicense
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259LicensedStepReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {request : Action name key value world error} -> {tag : RuleTag} ->
  (license : R259HeadLicense packet request tag) -> (step : R259StepAdvance packet) ->
  (transitionAction (headEdge step) = request, transitionTag (headEdge step) = tag,
    adjacentEarlyEnd (crossed step) = licenseEarly license)
r259LicensedStepReadback {name} {key} {world} {error} {value} {nameEq} {keyEq} license step =
  readback (licenseEdge license) (licenseRest license) (headEdge step) (headRest step)
    (trans (licensedSplit license) (sym (headExact step))) (licensedAction license) (licensedTag license)
    (adjacentEarlyChecked (crossed step)) (licensedChecked license)
  where
    0 readback : {before, at, leftEnd, rightEnd, end, expectedEnd, actualEnd : SystemState name key value world error} ->
      (left : Transition at leftEnd) -> (leftRest : Transitions leftEnd end) ->
      (right : Transition at rightEnd) -> (rightRest : Transitions rightEnd end) ->
      MoreTransitions left leftRest = MoreTransitions right rightRest ->
      {request : Action name key value world error} -> {tag : RuleTag} ->
      transitionAction left = request -> transitionTag left = tag ->
      checkedApplyAction @{nameEq} @{keyEq} (transitionAction right) before = Just (transitionTag right, actualEnd) ->
      checkedApplyAction @{nameEq} @{keyEq} request before = Just (tag, expectedEnd) ->
      (transitionAction right = request, transitionTag right = tag, actualEnd = expectedEnd)
    readback left leftRest _ _ Refl Refl Refl actual expected =
      (Refl, Refl, cong snd (justInjective (trans (sym actual) expected)))
