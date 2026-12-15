module DGamma.R266ContinuationFor

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258RootCursor
import DGamma.R263SourceBodyCut
import DGamma.R264AttachedCut
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import DGamma.R264SourceFinish
import DGamma.R266ResidualPrefix
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a strict interior requests the whole remaining original core.
||| A bare core or coincident boundary does not assert an obstruction.
public export
0 R266ContinuationFor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {word : List (Action name key value world error, RuleTag)} -> {body : Transitions start end} ->
  {cut : R263SourceBodyCut body word} -> R264SourceFinish nameEq keyEq owner cut -> Type
R266ContinuationFor old (R264BareSourceFinish _) = Unit
R266ContinuationFor old (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) = Unit
R266ContinuationFor {owner} old (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior inside) _) =
  R266ResidualPrefix old owner (coreResidue (innerCoreCut inside)) (transitionCount (coreResidue (innerCoreCut inside)))
