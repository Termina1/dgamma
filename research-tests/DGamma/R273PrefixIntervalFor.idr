module DGamma.R273PrefixIntervalFor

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
import DGamma.R266CrossedWidth
import DGamma.R266ResidualEnd
import DGamma.R266ResidualTerminal
import DGamma.R268CollectResidue
import DGamma.R268NativeCut
import DGamma.R268TerminalOwner
import DGamma.R272CoreFinish
import DGamma.R273PendingInterval

%default total
%unbound_implicits off

||| Bare and coincident source cuts do not enter the strict interval
||| analysis. The strict arm keeps the exact survivor or its exclusion.
public export
0 R273PrefixIntervalFor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, at : Nat} ->
  Nat -> (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at) ->
  {word : List (Action name key value world error, RuleTag)} -> {body : Transitions start end} ->
  {cut : R263SourceBodyCut body word} -> (original : R264SourceFinish nameEq keyEq owner cut) ->
  R266ContinuationFor old original -> Type
R273PrefixIntervalFor beginAt old (R264BareSourceFinish _) walk = Unit
R273PrefixIntervalFor beginAt old (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) walk = Unit
R273PrefixIntervalFor {nameEq} {keyEq} {owner} {root} {component} beginAt old
    (R264AttachedSourceFinish _ _ _ _ (R264StrictInterior _) _) walk =
  Either (R272CoreFinish owner (cutBack (originalOwnerSplit (r268CollectResidue walk))))
    (Not (R272CoreFinish owner (cutBack (originalOwnerSplit (r268CollectResidue walk)))),
     R273PendingInterval nameEq keyEq owner root component beginAt (residualEndAt (r266ResidualEnd walk))
       (rootSite (terminalRoot (r266ResidualEnd walk))))
