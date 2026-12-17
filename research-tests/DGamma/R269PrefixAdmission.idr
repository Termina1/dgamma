module DGamma.R269PrefixAdmission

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

import DGamma.R266ContinuationFor
import DGamma.R269WalkAdmission

%default total
%unbound_implicits off

||| No extra walk premise in the bare/coincident branches; strict
||| analysis consumes the exact producer links on the observed walk.
public export
0 R269PrefixAdmission : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {word : List (Action name key value world error, RuleTag)} -> {body : Transitions start end} ->
  {cut : R263SourceBodyCut body word} -> (original : R264SourceFinish nameEq keyEq owner cut) -> R266ContinuationFor old original -> Type
R269PrefixAdmission old (R264BareSourceFinish _) _ = Unit
R269PrefixAdmission old (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) _ = Unit
R269PrefixAdmission old (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior _) _) walk = R269WalkAdmission walk
