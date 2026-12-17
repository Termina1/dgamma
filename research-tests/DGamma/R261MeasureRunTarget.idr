module DGamma.R261MeasureRunTarget

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R259WordRun
import DGamma.R261TargetInterval
import DGamma.R261WordTargetInterval
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the winning run's own pending root site, changing only its numeric
||| index by the measured width. No search for another equal root action.
public export
0 r261MeasureRunTarget : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {word : List (Action name key value world error, RuleTag)} -> {run : R259RootRun fuel packet} ->
  R259WordRun word run -> R261TargetInterval word run
r261MeasureRunTarget {root} {component} realized = case r261WordTargetInterval realized of
  (at ** (reached ** (width, ends, sites))) => MkR261TargetInterval at reached ends width sites
    (replace {p = \index => R239MeasuredSite (OInsert root Root component) OInsertTag index (cursorTrace (rootCursor reached))}
      width (rootSite reached))
