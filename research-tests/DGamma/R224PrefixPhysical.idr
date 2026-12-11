module DGamma.R224PrefixPhysical

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Core
import DGamma.Coeffects
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.R222MacroOccurrence
import DGamma.R222SerialCheckedReplay
import DGamma.R222SerialReplayR214
import DGamma.R224PrefixReplay
import Data.List
import Data.Nat
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Select literally from the old prefix, then embed that physical edge
||| into the actual returned trace. No action comparison or search.
export
0 reachedOriginalPrefixHit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {initial, cut : SystemState name key value world error} ->
  (anchor : Transitions initial cut) -> {firstWord, secondWord, suffixWord : List (Action name key value world error)} ->
  (reached : LiteralPrefixReplay name key world error value nameEq keyEq anchor firstWord secondWord suffixWord) ->
  (n : Nat) -> LT n (transitionCount anchor) ->
  O19OccurrenceAt name key world error value (literalPrefixReached anchor reached) n
reachedOriginalPrefixHit anchor reached n bounded = o19EmbedLocalOrdinal (literalPrefixReached anchor reached)
  NoTransitions anchor (appendTransitions (alignedReplayTrace (replayFirst reached))
    (appendTransitions (alignedReplayTrace (replaySecond reached)) (alignedReplayTrace (replaySuffix reached))))
  Refl n (o19SelectOrdinal anchor n bounded)

||| First reached interval starts immediately at the old prefix length.
export
0 reachedFirstIntervalHit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {initial, cut : SystemState name key value world error} ->
  (anchor : Transitions initial cut) -> {firstWord, secondWord, suffixWord : List (Action name key value world error)} ->
  (reached : LiteralPrefixReplay name key world error value nameEq keyEq anchor firstWord secondWord suffixWord) ->
  (n : Nat) -> LT n (transitionCount (alignedReplayTrace (replayFirst reached))) ->
  O19OccurrenceAt name key world error value (literalPrefixReached anchor reached) (transitionCount anchor + n)
reachedFirstIntervalHit anchor reached n bounded = o19EmbedLocalOrdinal (literalPrefixReached anchor reached)
  anchor (alignedReplayTrace (replayFirst reached))
  (appendTransitions (alignedReplayTrace (replaySecond reached)) (alignedReplayTrace (replaySuffix reached)))
  Refl n (o19SelectOrdinal (alignedReplayTrace (replayFirst reached)) n bounded)

||| The second reached interval is measured after the actual first slice.
export
0 reachedSecondIntervalHit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {initial, cut : SystemState name key value world error} ->
  (anchor : Transitions initial cut) -> {firstWord, secondWord, suffixWord : List (Action name key value world error)} ->
  (reached : LiteralPrefixReplay name key world error value nameEq keyEq anchor firstWord secondWord suffixWord) ->
  (n : Nat) -> LT n (transitionCount (alignedReplayTrace (replaySecond reached))) ->
  O19OccurrenceAt name key world error value (literalPrefixReached anchor reached)
    ((transitionCount anchor + transitionCount (alignedReplayTrace (replayFirst reached))) + n)
reachedSecondIntervalHit {name} {key} {world} {error} {value} anchor reached n bounded =
  replace {p = O19OccurrenceAt name key world error value (literalPrefixReached anchor reached)}
    (cong (\count => count + n) (o19TransitionCountAppend anchor (alignedReplayTrace (replayFirst reached))))
    (o19EmbedLocalOrdinal (literalPrefixReached anchor reached)
      (appendTransitions anchor (alignedReplayTrace (replayFirst reached))) (alignedReplayTrace (replaySecond reached))
      (alignedReplayTrace (replaySuffix reached))
      (appendTransitionsAssociative anchor (alignedReplayTrace (replayFirst reached))
        (appendTransitions (alignedReplayTrace (replaySecond reached)) (alignedReplayTrace (replaySuffix reached))))
      n (o19SelectOrdinal (alignedReplayTrace (replaySecond reached)) n bounded))

||| Suffix starts after the two *reached* widths, and the hit comes from
||| the real reevaluated suffix, not an old suffix at a different prestate.
export
0 reachedSuffixIntervalHit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {initial, cut : SystemState name key value world error} ->
  (anchor : Transitions initial cut) -> {firstWord, secondWord, suffixWord : List (Action name key value world error)} ->
  (reached : LiteralPrefixReplay name key world error value nameEq keyEq anchor firstWord secondWord suffixWord) ->
  (n : Nat) -> LT n (transitionCount (alignedReplayTrace (replaySuffix reached))) ->
  O19OccurrenceAt name key world error value (literalPrefixReached anchor reached)
    (((transitionCount anchor + transitionCount (alignedReplayTrace (replayFirst reached))) +
      transitionCount (alignedReplayTrace (replaySecond reached))) + n)
reachedSuffixIntervalHit {name} {key} {world} {error} {value} anchor reached n bounded =
  replace {p = O19OccurrenceAt name key world error value (literalPrefixReached anchor reached)}
    (cong (\count => count + n) (trans
      (o19TransitionCountAppend (appendTransitions anchor (alignedReplayTrace (replayFirst reached)))
        (alignedReplayTrace (replaySecond reached)))
      (cong (\count => count + transitionCount (alignedReplayTrace (replaySecond reached)))
        (o19TransitionCountAppend anchor (alignedReplayTrace (replayFirst reached))))))
    (o19EmbedLocalOrdinal (literalPrefixReached anchor reached)
      (appendTransitions (appendTransitions anchor (alignedReplayTrace (replayFirst reached))) (alignedReplayTrace (replaySecond reached)))
      (alignedReplayTrace (replaySuffix reached)) NoTransitions
      (trans (cong (appendTransitions (appendTransitions (appendTransitions anchor (alignedReplayTrace (replayFirst reached)))
        (alignedReplayTrace (replaySecond reached)))) (nilRight (alignedReplayTrace (replaySuffix reached))))
        (trans (appendTransitionsAssociative (appendTransitions anchor (alignedReplayTrace (replayFirst reached)))
          (alignedReplayTrace (replaySecond reached)) (alignedReplayTrace (replaySuffix reached)))
          (appendTransitionsAssociative anchor (alignedReplayTrace (replayFirst reached))
            (appendTransitions (alignedReplayTrace (replaySecond reached)) (alignedReplayTrace (replaySuffix reached))))))
      n (o19SelectOrdinal (alignedReplayTrace (replaySuffix reached)) n bounded))
  where
    0 nilRight : {a, b : SystemState name key value world error} -> (spine : Transitions a b) ->
      appendTransitions spine NoTransitions = spine
    nilRight NoTransitions = Refl
    nilRight (MoreTransitions step rest) = cong (MoreTransitions step) (nilRight rest)
