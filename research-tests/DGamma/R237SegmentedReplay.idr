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

||| Evaluate at the *returned* states, not at externally nominated cuts.
||| Failure in any segment returns Nothing; the original front is never replayed.
public export
r237ReplaySegments : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {0 first : SystemState name key value world error} ->
  (cut : SystemState name key value world error) ->
  (originalFront : Transitions first cut) ->
  (rightRequests, leftRequests, suffixRequests : List (Action name key value world error)) ->
  Maybe (SegmentedReplay name key world error value nameEq keyEq originalFront
    rightRequests leftRequests suffixRequests)
r237ReplaySegments nameEq keyEq cut originalFront rightRequests leftRequests suffixRequests =
  case macroReplayRequestsAligned nameEq keyEq cut rightRequests of
    Nothing => Nothing
    Just right => case macroReplayRequestsAligned nameEq keyEq (alignedReplayEnd right) leftRequests of
      Nothing => Nothing
      Just left => case macroReplayRequestsAligned nameEq keyEq (alignedReplayEnd left) suffixRequests of
        Nothing => Nothing
        Just suffix => Just (MkSegmentedReplay right left suffix
          (appendTransitions originalFront (appendTransitions (alignedReplayTrace right)
            (appendTransitions (alignedReplayTrace left) (alignedReplayTrace suffix)))) Refl)

||| Select the two complete source words. The only supplied permutation is
||| the candidate name map; no reached state, reference, or target license
||| is an input. An illegal requested schedule simply fails.
public export
r237ReplaySelected : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {leftActor, rightActor : name} ->
  {0 first, end : SystemState name key value world error} -> {0 source : Transitions first end} ->
  (left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor source) ->
  (right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor source) ->
  (0 order : BlockBefore name key world error value nameEq keyEq source leftActor rightActor left right) ->
  (0 adjacent : transitionCount (betweenBlocks order) = 0) ->
  (rho : NameBijection name) ->
  Maybe (SegmentedReplay name key world error value nameEq keyEq (traceBeforeBlock left)
    (map (macroRenameAction (renameForward rho)) (macroNativeWord (r237CompleteBlock right)))
    (map (macroRenameAction (renameForward rho)) (macroNativeWord (r237CompleteBlock left)))
    (macroNativeWord (traceAfterBlock right)))
r237ReplaySelected nameEq keyEq left right order adjacent rho =
  r237ReplaySegments nameEq keyEq (blockPreStart left) (traceBeforeBlock left)
    (map (macroRenameAction (renameForward rho)) (macroNativeWord (r237CompleteBlock right)))
    (map (macroRenameAction (renameForward rho)) (macroNativeWord (r237CompleteBlock left)))
    (macroNativeWord (traceAfterBlock right))
