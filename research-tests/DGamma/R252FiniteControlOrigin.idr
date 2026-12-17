module DGamma.R252FiniteControlOrigin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.Metatheory
import DGamma.R246TypedForwardReadback
import DGamma.R247ControlPhase
import DGamma.R248NativeControlPhase
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a real source Retire/Remove occurrence through a successful
||| finite replay, then inspect the returned evaluator edge for its actual
||| row and phase. This is not a withdrawal correspondence theorem.
public export
0 r252FiniteControlOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  AlignedTransitions name key world error value nameEq keyEq target ->
  (actor : name) -> {action : Action name key value world error} -> (control : O19LocalControl actor action) ->
  (original : LocatedActionOccurrence action source) ->
  (reached : LocatedActionOccurrence action target ** row : Fiber name key value world error **
    (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) reached) = locatedActionOrdinal original,
     transitionTag (locatedTransition reached) = transitionTag (locatedTransition original),
     lookupFiber @{nameEq} actor (registry (actionBeforeState reached)) = Just row,
     R247ControlPhase nameEq control (actionBeforeState reached) (actionAfterState reached) (transitionTag (locatedTransition reached)) row))
r252FiniteControlOrigin {nameEq} {keyEq} chain aligned actor control original =
  case r246TypedForwardReadback chain original of
    (reached ** (origin, tag, _)) => case r248NativeControlPhase nameEq keyEq aligned actor control reached of
      (row ** (found, phase)) => (reached ** row ** (origin, tag, found, phase))
