module DGamma.R249OrdinalAcrossCrossings

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.R249CrossingRejectsAction
import DGamma.R249OtherActionOrdinal
import Decidable.Equality

%default total
%unbound_implicits off

||| Equality of this particular physical ordinal is earned only when the
||| action is absent at the original coordinates of BOTH crossing windows.
public export
0 r249OrdinalAcrossCrossings :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceInitial, sourceFinal, currentInitial, currentFinal, targetFinal : SystemState name key value world error} ->
  {source : Transitions sourceInitial sourceFinal} -> {current : Transitions currentInitial currentFinal} ->
  {target : Transitions currentInitial targetFinal} ->
  {leftActor, rightActor : name} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor source} ->
  {origins : ActionRegistrationReplayCorrespondence name key world error value source current} ->
  {positions : List (Nat, Nat)} ->
  {steps : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq current target} ->
  DerivationCrossesBlockPositions name key world error value protocol nameEq keyEq source leftBlock rightBlock origins steps positions ->
  (action : Action name key value world error) ->
  ((offset : Nat) -> rawClosingActionAt name key world error value (transitionCount (traceBeforeBlock leftBlock) + offset) source = Just action -> Void) ->
  ((offset : Nat) -> rawClosingActionAt name key world error value (transitionCount (traceBeforeBlock rightBlock) + offset) source = Just action -> Void) ->
  (hit : LocatedActionOccurrence action target) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence steps) hit) = locatedActionOrdinal hit
r249OrdinalAcrossCrossings BlockCrossingsDone action noLeft noRight hit = Refl
r249OrdinalAcrossCrossings
    (BlockCrossingsStep {leftPosition} {rightPosition} current prior left right suffix order diamond step target rest origins leftLabel rightLabel positions crossed)
    action noLeft noRight hit =
  trans (r249OtherActionOrdinal step action
    (r249CrossingRejectsAction leftLabel (noLeft leftPosition))
    (r249CrossingRejectsAction rightLabel (noRight rightPosition))
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence rest) hit))
    (r249OrdinalAcrossCrossings crossed action noLeft noRight hit)
