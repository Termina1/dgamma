module DGamma.R259StepWhenLicensed

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258RootCursor
import DGamma.R259StepRefusal
import DGamma.R259StepAdvance
import DGamma.R259StepCursor
import DGamma.R259HeadLicense
import DGamma.R259LicensedCursorNotRefused
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259StepWhenLicensed : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {request : Action name key value world error} -> {tag : RuleTag} -> R259HeadLicense packet request tag ->
  (step : R259StepAdvance packet ** r259StepCursor protocol nameEq keyEq root component packet = Right step)
r259StepWhenLicensed {protocol} {nameEq} {keyEq} {root} {component} {packet} license =
  consume (r259StepCursor protocol nameEq keyEq root component packet) Refl
  where
    0 consume : (seen : Either (R259StepRefusal packet) (R259StepAdvance packet)) ->
      r259StepCursor protocol nameEq keyEq root component packet = seen ->
      (step : R259StepAdvance packet ** r259StepCursor protocol nameEq keyEq root component packet = Right step)
    consume (Left refusal) observed = void (r259LicensedCursorNotRefused license refusal)
    consume (Right step) observed = (step ** observed)
