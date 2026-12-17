module DGamma.R272StopCutFor

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.R258RootCursor
import DGamma.R263SourceBodyCut
import DGamma.R264AttachedCut
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import DGamma.R264SourceFinish
import DGamma.R266ContinuationFor
import DGamma.R266ResidualPrefix
import DGamma.R272RemainingRequest
import DGamma.R272StopGeometry

%default total
%unbound_implicits off

||| Only a strict original cut has a residual request and a possible
||| WidthStop. Do not assign a stop geometry to either trivial branch.
public export
0 R272StopCutFor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, at : Nat} ->
  (sourceAt : Nat) -> (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at) ->
  {word : List (Action name key value world error, RuleTag)} -> {body : Transitions start end} ->
  {cut : R263SourceBodyCut body word} -> (original : R264SourceFinish nameEq keyEq owner cut) ->
  R266ContinuationFor old original -> Type
R272StopCutFor sourceAt old (R264BareSourceFinish _) walk = Unit
R272StopCutFor sourceAt old (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) walk = Unit
R272StopCutFor sourceAt old (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior _) _) walk =
  (untried : Nat) -> (0 positive : r272RemainingRequest walk = S untried) -> R272StopGeometry {sourceAt} walk
