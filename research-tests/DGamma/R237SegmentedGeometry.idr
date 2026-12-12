module DGamma.R237SegmentedGeometry

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R222SerialCheckedReplay
import DGamma.R222SerialReplayR214
import DGamma.R236NativeTape
import DGamma.R237SegmentedReplay
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native alignment is stable under literal concatenation. The same
||| dictionaries remain in every Fired witness, including both endings.
public export
0 r237AlignedAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, mid, end : SystemState name key value world error} ->
  {left : Transitions first mid} -> {right : Transitions mid end} ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  AlignedTransitions name key world error value nameEq keyEq (appendTransitions left right)
r237AlignedAppend AlignedEnd aligned = aligned
r237AlignedAppend {right} (AlignedStep action tag equation tail rest) aligned =
  AlignedStep action tag equation (appendTransitions tail right) (r237AlignedAppend rest aligned)

||| Read actions in their actual concatenated order.
public export
0 r237NativeWordAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, mid, end : SystemState name key value world error} ->
  (left : Transitions first mid) -> (right : Transitions mid end) ->
  macroNativeWord (appendTransitions left right) = macroNativeWord left ++ macroNativeWord right
r237NativeWordAppend NoTransitions right = Refl
r237NativeWordAppend (MoreTransitions (Fired _ _ action _ _) rest) right =
  cong (action ::) (r237NativeWordAppend rest right)

||| Each physical edge contributes one request, including Begin and
||| controls in the forced tail. The width is not a membership test.
public export
0 r237WordLength : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> (run : Transitions first end) ->
  transitionCount run = length (macroNativeWord run)
r237WordLength NoTransitions = Refl
r237WordLength (MoreTransitions (Fired _ _ _ _ _) rest) = cong S (r237WordLength rest)

||| Measure all three actual returned tapes against their own request words.
public export
0 r237SegmentWidths : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, cut : SystemState name key value world error} -> {originalFront : Transitions first cut} ->
  {rr, rl, rs : List (Action name key value world error)} ->
  (out : SegmentedReplay name key world error value nameEq keyEq originalFront rr rl rs) ->
  (transitionCount (alignedReplayTrace (replayRight out)) = length rr,
   transitionCount (alignedReplayTrace (replayLeft out)) = length rl,
   transitionCount (alignedReplayTrace (replaySuffix out)) = length rs)
r237SegmentWidths out =
  (trans (r237WordLength (alignedReplayTrace (replayRight out))) (cong length (alignedReplayExactWord (replayRight out))),
   trans (r237WordLength (alignedReplayTrace (replayLeft out))) (cong length (alignedReplayExactWord (replayLeft out))),
   trans (r237WordLength (alignedReplayTrace (replaySuffix out))) (cong length (alignedReplayExactWord (replaySuffix out))))

||| Read the right window from the actual global output, at the end of
||| the exact original prefix. The result retains both dependent cut states.
public export
0 r237RightLocatedSlice : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, cut : SystemState name key value world error} -> (originalFront : Transitions first cut) ->
  {rr, rl, rs : List (Action name key value world error)} ->
  (out : SegmentedReplay name key world error value nameEq keyEq originalFront rr rl rs) ->
  r236ReadNativeSlice (transitionCount originalFront) (length rr) (reachedTape out) =
    (cut ** alignedReplayEnd (replayRight out) ** alignedReplayTrace (replayRight out))
r237RightLocatedSlice originalFront out =
  rewrite sym (Builtin.fst (r237SegmentWidths out)) in rewrite reachedAssembly out in
    r236NativeSliceAppend originalFront (alignedReplayTrace (replayRight out))
      (appendTransitions (alignedReplayTrace (replayLeft out)) (alignedReplayTrace (replaySuffix out)))

||| Read the second physical window at the true prefix-plus-right cut,
||| without any unproved equality of two global runs.
public export
0 r237LeftLocatedSlice : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, cut : SystemState name key value world error} -> (originalFront : Transitions first cut) ->
  {rr, rl, rs : List (Action name key value world error)} ->
  (out : SegmentedReplay name key world error value nameEq keyEq originalFront rr rl rs) ->
  r236ReadNativeSlice (transitionCount originalFront + length rr) (length rl) (reachedTape out) =
    (alignedReplayEnd (replayRight out) ** alignedReplayEnd (replayLeft out) ** alignedReplayTrace (replayLeft out))
r237LeftLocatedSlice originalFront out =
  rewrite sym (Builtin.fst (r237SegmentWidths out)) in
  rewrite sym (Builtin.fst (Builtin.snd (r237SegmentWidths out))) in
  rewrite sym (r236NativeAppendCount originalFront (alignedReplayTrace (replayRight out))) in
  rewrite reachedAssembly out in
  rewrite sym (appendTransitionsAssociative originalFront (alignedReplayTrace (replayRight out))
    (appendTransitions (alignedReplayTrace (replayLeft out)) (alignedReplayTrace (replaySuffix out)))) in
    r236NativeSliceAppend (appendTransitions originalFront (alignedReplayTrace (replayRight out)))
      (alignedReplayTrace (replayLeft out)) (alignedReplayTrace (replaySuffix out))

||| The actual remaining suffix begins after both adjacent, ordered local
||| widths, and is the suffix check's returned native tape.
public export
0 r237SuffixLocatedSlice : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, cut : SystemState name key value world error} -> (originalFront : Transitions first cut) ->
  {rr, rl, rs : List (Action name key value world error)} ->
  (out : SegmentedReplay name key world error value nameEq keyEq originalFront rr rl rs) ->
  r236DropNative ((transitionCount originalFront + length rr) + length rl) (reachedTape out) =
    (alignedReplayEnd (replayLeft out) ** alignedReplayTrace (replaySuffix out))
r237SuffixLocatedSlice originalFront out =
  rewrite sym (Builtin.fst (r237SegmentWidths out)) in
  rewrite sym (Builtin.fst (Builtin.snd (r237SegmentWidths out))) in
  rewrite sym (r236NativeAppendCount originalFront (alignedReplayTrace (replayRight out))) in
  rewrite sym (r236NativeAppendCount (appendTransitions originalFront (alignedReplayTrace (replayRight out)))
    (alignedReplayTrace (replayLeft out))) in
  rewrite reachedAssembly out in
  rewrite sym (appendTransitionsAssociative originalFront (alignedReplayTrace (replayRight out))
    (appendTransitions (alignedReplayTrace (replayLeft out)) (alignedReplayTrace (replaySuffix out)))) in
  rewrite sym (appendTransitionsAssociative (appendTransitions originalFront (alignedReplayTrace (replayRight out)))
    (alignedReplayTrace (replayLeft out)) (alignedReplayTrace (replaySuffix out))) in
    r236NativeDroppedAppend (appendTransitions (appendTransitions originalFront (alignedReplayTrace (replayRight out)))
      (alignedReplayTrace (replayLeft out))) (alignedReplayTrace (replaySuffix out))
