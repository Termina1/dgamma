module DGamma.R265TargetNeighborSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R263ResidueSiteOnSource
import DGamma.R265RunTailTarget
import DGamma.R265SourceNeighbor
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the selected post-Finish source site into the reached tape at
||| exactly one cell past the pending root. Both labels remain literal.
public export
0 r265TargetNeighborSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (located : R263LocatedCore block interval) ->
  (neighbor : R265SourceNeighbor nameEq keyEq owner (sourceCut located) (traceAfterBlock block)) ->
  R239MeasuredSite (transitionAction (sourceNeighborEdge neighbor)) (transitionTag (sourceNeighborEdge neighbor))
    (S (targetRootOrdinal interval)) (cursorTrace (rootCursor (targetRootCursor interval)))
r265TargetNeighborSite {position} {packet} {word} {block} {interval} located neighbor =
  r265RunTailTarget (targetTerminal interval) reflexive
    (replace {p = \at => R239MeasuredSite (transitionAction (sourceNeighborEdge neighbor))
      (transitionTag (sourceNeighborEdge neighbor)) at (cursorTrace (rootCursor packet))}
      (trans (cong (+ S (length word + Z)) (sourceContact located))
        (trans (cong (\remaining => S (position + S remaining)) (plusZeroRightNeutral (length word)))
          (cong S (sym (targetWidth interval)))))
      (r263ResidueSiteOnSource block (sourceCut located) (sourceNeighborSite neighbor)))
