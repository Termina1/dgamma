module DGamma.R237SegmentedReplay

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R222MacroOccurrence
import DGamma.R222SerialReplayR214
import DGamma.R222SerialCheckedReplay
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The complete executable request source includes the selected Begin.
public export
r237CompleteBlock : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {0 first, end : SystemState name key value world error} -> {0 run : Transitions first end} ->
  (window : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner run) ->
  Transitions (blockPreStart window) (blockEnd window)
r237CompleteBlock window = MoreTransitions (beginTransition (blockOpening window)) (blockBody window)

||| Three separately evaluated segments with actual state-dependent indices.
||| The prefix is not a request list: it is the original physical tape.
public export
record SegmentedReplay
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {first, cut : SystemState name key value world error}
  (originalFront : Transitions first cut)
  (rightRequests, leftRequests, suffixRequests : List (Action name key value world error)) where
  constructor MkSegmentedReplay
  replayRight : MacroAlignedReplay name key world error value nameEq keyEq cut rightRequests
  replayLeft : MacroAlignedReplay name key world error value nameEq keyEq
    (alignedReplayEnd replayRight) leftRequests
  replaySuffix : MacroAlignedReplay name key world error value nameEq keyEq
    (alignedReplayEnd replayLeft) suffixRequests
  reachedTape : Transitions first (alignedReplayEnd replaySuffix)
  0 reachedAssembly : reachedTape = appendTransitions originalFront
    (appendTransitions (alignedReplayTrace replayRight)
      (appendTransitions (alignedReplayTrace replayLeft) (alignedReplayTrace replaySuffix)))
