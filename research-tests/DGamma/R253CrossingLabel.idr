module DGamma.R253CrossingLabel

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Relate an actual adjacent node's label to the physical read at the
||| original block coordinate certified by that node.
public export
0 r253CrossingLabel :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceInitial, sourceFinal, currentInitial, currentFinal : SystemState name key value world error} ->
  {source : Transitions sourceInitial sourceFinal} -> {current : Transitions currentInitial currentFinal} ->
  {origins : ActionRegistrationReplayCorrespondence name key world error value source current} ->
  {actor : name} -> {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor source} ->
  {position, ordinal : Nat} -> {request : Action name key value world error} ->
  NodeCrossesSourceBlockPosition name key world error value nameEq keyEq source current origins block position request ordinal ->
  rawClosingActionAt name key world error value (transitionCount (traceBeforeBlock block) + position) source = Just request
r253CrossingLabel {name} {key} {world} {error} {value} {source} {origins} {request} labelled =
  trans (cong (\point => rawClosingActionAt name key world error value point source) (sym (sourceNodeIsExactBlockPosition labelled)))
    (rawClosingActionAtLocated name key world error value source request (replayActionOrigin origins (currentNodeOccurrence labelled)))
