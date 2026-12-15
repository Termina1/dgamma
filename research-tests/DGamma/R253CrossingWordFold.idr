module DGamma.R253CrossingWordFold

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.R253AdjacentWord
import DGamma.R253CrossingLabel
import DGamma.R253WordRuns
import DGamma.R253WordRunStep
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The authentic finite trace lands in the bounded label search, using
||| the original coordinates and proved bounds of every actual crossing.
public export
0 r253CrossingWordFold :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceInitial, sourceFinal, currentInitial, currentFinal, targetFinal : SystemState name key value world error} ->
  {source : Transitions sourceInitial sourceFinal} -> {current : Transitions currentInitial currentFinal} ->
  {target : Transitions currentInitial targetFinal} -> {earlyActor, lateActor : name} ->
  {early : LocatedOpenEpisodeBlock name key world error value nameEq keyEq earlyActor source} ->
  {late : LocatedOpenEpisodeBlock name key world error value nameEq keyEq lateActor source} ->
  {origins : ActionRegistrationReplayCorrespondence name key world error value source current} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq current target} ->
  {positions : List (Nat, Nat)} ->
  DerivationCrossesBlockPositions name key world error value protocol nameEq keyEq source early late origins chain positions ->
  ((i, j : Nat) -> Elem (i, j) positions ->
    (LTE (S i) (actorBlockTransitionCount early), LTE (S j) (actorBlockTransitionCount late))) ->
  (leftOK, rightOK : Action name key value world error -> Bool) ->
  ((i : Nat) -> LTE (S i) (actorBlockTransitionCount early) -> (label : Action name key value world error) ->
    rawClosingActionAt name key world error value (transitionCount (traceBeforeBlock early) + i) source = Just label -> leftOK label = True) ->
  ((j : Nat) -> LTE (S j) (actorBlockTransitionCount late) -> (label : Action name key value world error) ->
    rawClosingActionAt name key world error value (transitionCount (traceBeforeBlock late) + j) source = Just label -> rightOK label = True) ->
  Elem (o19ActionWord target) (r253WordRuns leftOK rightOK (finiteAdjacentSwapNodeCount chain) (o19ActionWord current))
r253CrossingWordFold BlockCrossingsDone bound leftOK rightOK approveLeft approveRight = Here
r253CrossingWordFold
    (BlockCrossingsStep {leftPosition} {rightPosition} current prior left right tail orientation diamond result target
      rest origins leftLabel rightLabel positions crossed) bound leftOK rightOK approveLeft approveRight =
  r253WordRunStep (finiteAdjacentSwapNodeCount rest)
    (r253AdjacentWord result leftOK rightOK
      (approveLeft leftPosition (fst (bound leftPosition rightPosition Here)) (transitionAction left) (r253CrossingLabel leftLabel))
      (approveRight rightPosition (snd (bound leftPosition rightPosition Here)) (transitionAction right) (r253CrossingLabel rightLabel)))
    (r253CrossingWordFold crossed (\i, j, member => bound i j (There member)) leftOK rightOK approveLeft approveRight)
