module DGamma.R274PendingReleaseFor

import Data.List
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
import DGamma.R266ResidualEnd
import DGamma.R266ResidualTerminal
import DGamma.R273PendingInterval

%default total
%unbound_implicits off

||| Only for the strict source-core continuation. The conclusion speaks
||| about a proposed release of pending in the exact [Begin,pending) body.
public export
0 R274PendingReleaseFor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, at : Nat} ->
  Nat -> (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at) ->
  {word : List (Action name key value world error, RuleTag)} -> {body : Transitions start end} ->
  {cut : R263SourceBodyCut body word} -> (original : R264SourceFinish nameEq keyEq owner cut) ->
  R266ContinuationFor old original -> Type
R274PendingReleaseFor beginAt old (R264BareSourceFinish _) walk = Unit
R274PendingReleaseFor beginAt old (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) walk = Unit
R274PendingReleaseFor {nameEq} {keyEq} {owner} {root} {component} beginAt old
    (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior _) _) walk =
  (observed : R273PendingInterval nameEq keyEq owner root component beginAt (residualEndAt (r266ResidualEnd walk))
    (rootSite (terminalRoot (r266ResidualEnd walk)))) -> Not (AttachedRelease name key world error value nameEq owner (R273PendingInterval.body observed) component)
