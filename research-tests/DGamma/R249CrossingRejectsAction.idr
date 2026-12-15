module DGamma.R249CrossingRejectsAction

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| A crossing label supplies the original block coordinate of this node.
||| Refute any candidate request that has no physical read at that coordinate.
public export
0 r249CrossingRejectsAction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceInitial, sourceFinal, currentInitial, currentFinal : SystemState name key value world error} ->
  {source : Transitions sourceInitial sourceFinal} -> {current : Transitions currentInitial currentFinal} ->
  {origins : ActionRegistrationReplayCorrespondence name key world error value source current} ->
  {actor : name} -> {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor source} ->
  {position, ordinal : Nat} -> {request, forbidden : Action name key value world error} ->
  (label : NodeCrossesSourceBlockPosition name key world error value nameEq keyEq source current origins block position request ordinal) ->
  (rawClosingActionAt name key world error value (transitionCount (traceBeforeBlock block) + position) source = Just forbidden -> Void) ->
  request = forbidden -> Void
r249CrossingRejectsAction {name} {key} {world} {error} {value} {source} {origins} {request} label absent same =
  absent (trans (cong (\point => rawClosingActionAt name key world error value point source) (sym (sourceNodeIsExactBlockPosition label)))
    (trans (rawClosingActionAtLocated name key world error value source request (replayActionOrigin origins (currentNodeOccurrence label))) (cong Just same)))
