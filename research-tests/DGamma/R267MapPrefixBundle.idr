module DGamma.R267MapPrefixBundle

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
import DGamma.R267MapBundleCells
import DGamma.R267MappedForPrefix
import DGamma.R267OpenFirstBundle
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the original core/bundle boundary, not a purported target bundle
||| split. The successful prefix changes the map, never the source of a cell.
public export
0 r267MapPrefixBundle : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, startAt : Nat} ->
  (sourcePacket : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt) ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin startAt) ->
  (opening : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
    (cursorTrace (rootCursor sourcePacket)) (cursorTrace (rootCursor old))) ->
  (front : Transitions initial start) -> {word : List (Action name key value world error, RuleTag)} ->
  {body : Transitions start end} -> (outside : Transitions end (cursorFinal (rootCursor sourcePacket))) ->
  appendTransitions front (appendTransitions body outside) = cursorTrace (rootCursor sourcePacket) ->
  {cut : R263SourceBodyCut body word} -> (original : R264SourceFinish nameEq keyEq owner cut) ->
  (walk : R266ContinuationFor old original) -> R267MappedForPrefix sourcePacket old opening front original walk
r267MapPrefixBundle sourcePacket old opening front outside split (R264BareSourceFinish _) walk = ()
r267MapPrefixBundle sourcePacket old opening front outside split
    (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _) walk = ()
r267MapPrefixBundle sourcePacket old opening front outside split
    (R264AttachedSourceFinish core bundle _ _ (R264StrictInterior _) firstRoot) walk =
  r267MapBundleCells (cursorTrace (rootCursor sourcePacket))
    (o19AppendFinite opening (residualHistory (r266ResidualEnd walk))) (appendTransitions front core) outside
    (trans (appendTransitionsAssociative front core (appendTransitions bundle outside))
      (trans (cong (appendTransitions front) (sym (appendTransitionsAssociative core bundle outside))) split))
    (r267OpenFirstBundle firstRoot)
