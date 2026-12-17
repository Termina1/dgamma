module DGamma.R265JudgeLocatedNeighbor

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R265ObservePairGuard
import DGamma.R265ReachedHead
import DGamma.R265ReachedVerdict
import DGamma.R265SourceNeighbor
import DGamma.R265TargetNeighborSite
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the original first residual cell to the actual right edge and
||| feed that edge, not its source row, to the native guard decision.
public export
0 r265JudgeLocatedNeighbor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) ->
  (neighbor : R265SourceNeighbor nameEq keyEq owner (sourceCut located) (traceAfterBlock block)) ->
  R265ReachedVerdict (targetRootCursor interval) owner
    (transitionAction (sourceNeighborEdge neighbor)) (transitionTag (sourceNeighborEdge neighbor))
r265JudgeLocatedNeighbor {owner} {interval} located neighbor = judge (r265TargetNeighborSite located neighbor)
  where
    0 judge : R239MeasuredSite (transitionAction (sourceNeighborEdge neighbor)) (transitionTag (sourceNeighborEdge neighbor))
      (S (targetRootOrdinal interval)) (cursorTrace (rootCursor (targetRootCursor interval))) ->
      R265ReachedVerdict (targetRootCursor interval) owner
        (transitionAction (sourceNeighborEdge neighbor)) (transitionTag (sourceNeighborEdge neighbor))
    judge site = case r265ReachedHead (targetRootCursor interval) site of
      (view ** tag) => MkR265ReachedVerdict site view tag
        (r265ObservePairGuard (targetRootCursor interval) (sourceNeighborRole neighbor) view)
