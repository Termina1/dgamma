module DGamma.R267MapCell

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R246TypedForwardReadback
import DGamma.R266EmbedOccurrence
import DGamma.R266SameOccurrenceCut
import DGamma.R267MappedCell
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the selected local edge through the literal source split and
||| follow its physical origin to the actual return of the history.
public export
0 r267MapCell : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, start, end : SystemState name key value world error} ->
  (source : Transitions initial sourceEnd) -> {target : Transitions initial targetEnd} ->
  (front : Transitions initial start) -> (segment : Transitions start end) -> (outside : Transitions end sourceEnd) ->
  appendTransitions front (appendTransitions segment outside) = source ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {request : Action name key value world error} -> (local : LocatedActionOccurrence request segment) ->
  R267MappedCell chain (transitionCount front) local
r267MapCell source front segment outside split chain local =
  case r266EmbedOccurrence source front segment outside split local of
    (original ** (cut, at, originalTag)) => case r246TypedForwardReadback chain original of
      (hit ** (origin, tag, _)) => MkR267MappedCell hit (trans origin at)
        (trans (r266SameOccurrenceCut (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) original origin) cut)
        (trans tag originalTag)
