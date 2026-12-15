module DGamma.R259LicensedCursorNotRefused

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259ActivationKind
import DGamma.R259PairRefusal
import DGamma.R259StepRefusal
import DGamma.R259HeadLicense
import DGamma.R259LicensedPairNotRefused
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259LicensedCursorNotRefused : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {request : Action name key value world error} -> {tag : RuleTag} ->
  R259HeadLicense packet request tag -> Not (R259StepRefusal packet)
r259LicensedCursorNotRefused license (R259AtEnd empty) =
  case trans (cong transitionCount (licensedSplit license)) empty of Refl impossible
r259LicensedCursorNotRefused {name} {key} {world} {error} {value} {nameEq} {keyEq} {root} {packet}
    license (R259AtNeighbor right rest exact denied) =
  sameHead (licenseEdge license) (licenseRest license) right rest
    (trans (licensedSplit license) (sym exact)) (licensedAction license) (licensedTag license)
    (licensedKind license) (licensedDistinct license) (licenseEarly license) (licensedChecked license) denied
  where
    0 sameHead : {before, at, leftEnd, rightEnd, end : SystemState name key value world error} ->
      (left : Transition at leftEnd) -> (leftRest : Transitions leftEnd end) ->
      (right : Transition at rightEnd) -> (rightRest : Transitions rightEnd end) ->
      MoreTransitions left leftRest = MoreTransitions right rightRest ->
      {request : Action name key value world error} -> {tag : RuleTag} ->
      transitionAction left = request -> transitionTag left = tag -> R259ActivationKind request tag ->
      Not (transitionActor left = root) -> (early : SystemState name key value world error) ->
      checkedApplyAction @{nameEq} @{keyEq} request before = Just (tag, early) ->
      Not (R259PairRefusal nameEq keyEq before root right)
    sameHead left leftRest _ _ Refl Refl Refl kind distinct early checked =
      r259LicensedPairNotRefused left kind distinct checked
