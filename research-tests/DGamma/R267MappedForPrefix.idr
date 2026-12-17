module DGamma.R267MappedForPrefix

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R258RootCursor
import DGamma.R263SourceBodyCut
import DGamma.R264AttachedCut
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import DGamma.R264SourceFinish
import DGamma.R266ContinuationFor
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R267BundleCells
import DGamma.R267OpenFirstBundle
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a strict-interior attached result requests this traversal. Each
||| image uses the same successful finite history as the R266 release,
||| including when the residual walk stops at a local refusal.
public export
0 R267MappedForPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, startAt : Nat} ->
  (sourcePacket : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt) ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin startAt) ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
    (cursorTrace (rootCursor sourcePacket)) (cursorTrace (rootCursor old)) ->
  Transitions initial start -> {word : List (Action name key value world error, RuleTag)} -> {body : Transitions start end} ->
  {cut : R263SourceBodyCut body word} -> (original : R264SourceFinish nameEq keyEq owner cut) ->
  R266ContinuationFor old original -> Type
R267MappedForPrefix sourcePacket old opening front (R264BareSourceFinish _) walk = Unit
R267MappedForPrefix sourcePacket old opening front (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) walk = Unit
R267MappedForPrefix sourcePacket old opening front (R264AttachedSourceFinish core _ _ _ (R264StrictInterior _) firstRoot) walk =
  R267BundleCells (o19AppendFinite opening (residualHistory (r266ResidualEnd walk)))
    (appendTransitions front core) (r267OpenFirstBundle firstRoot)
