module DGamma.R242SealTail

import DGamma.Calculus
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R222SerialCheckedReplay
import DGamma.R240SealedHead
import DGamma.R242NativeWord
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| The first seal starts at the old Finish cell. The second starts at
||| the actual remainder of the first seal's returned tape. Cancel exactly
||| that head through its physical split, not by searching for a Finish.
public export
0 r242OriginalTailWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {before, tailStart, originalEnd, reachedStart, reachedEnd, lastStart, lastEnd : SystemState name key value world error} ->
  (head : Transition before tailStart) -> (tail : Transitions tailStart originalEnd) ->
  (firstReached : Transitions reachedStart reachedEnd) ->
  (view : R240SuffixHead firstReached (transitionAction head)) ->
  (secondReached : Transitions lastStart lastEnd) ->
  SealedSuffixReplaySpine name key world error value nameEq keyEq (MoreTransitions head tail) firstReached ->
  SealedSuffixReplaySpine name key world error value nameEq keyEq (suffixRest view) secondReached ->
  macroNativeWord secondReached = macroNativeWord tail
r242OriginalTailWord nameEq keyEq head tail firstReached view secondReached firstSeal secondSeal =
  trans (sym (r242NativeWordObservation secondReached))
    (trans (o19SealedActionWord nameEq keyEq secondSeal)
      (trans (Builtin.snd (consInjective
        (trans (cong o19ActionWord (suffixSplit view)) (o19SealedActionWord nameEq keyEq firstSeal))))
        (r242NativeWordObservation tail)))
