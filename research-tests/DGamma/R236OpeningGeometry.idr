module DGamma.R236OpeningGeometry

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19GridCertificationSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R236NativeTape
import DGamma.R236ReselectionGeometry
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The opening-inclusive prefix extends the actual earlier prefix by one.
export
0 r236OpeningCount :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
  (window : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner run) ->
  transitionCount (prefixToBlockOpening window) = S (transitionCount (traceBeforeBlock window))
r236OpeningCount window =
  trans (r236NativeAppendCount (traceBeforeBlock window) (MoreTransitions (beginTransition (blockOpening window)) NoTransitions))
    (trans (sym (plusSuccRightSucc (transitionCount (traceBeforeBlock window)) 0))
      (cong S (plusZeroRightNeutral (transitionCount (traceBeforeBlock window)))))

||| The opening-inclusive native prefix contains its own Begin, not any
||| claimed occurrence in some separately chosen trace.
export
0 r236BeginInOpeningPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
  (window : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner run) ->
  Elem (LBegin owner) (o19ActionWord (prefixToBlockOpening window))
r236BeginInOpeningPrefix {owner} window =
  replace {p = Elem (LBegin owner)}
    (sym (o19ActionWordAppend (traceBeforeBlock window) (MoreTransitions (beginTransition (blockOpening window)) NoTransitions)))
    (Builtin.snd (o19ElemAppendInjections (o19ActionWord (traceBeforeBlock window)) [LBegin owner]) Here)

||| A strictly earlier opening would place its actual Begin in the later
||| window's forbidden prefix. The earlier body may freely overlap it.
export
0 r236NoStrictlyEarlierOpening :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
  (one, other : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner run) ->
  Not (LT (transitionCount (traceBeforeBlock one)) (transitionCount (traceBeforeBlock other)))
r236NoStrictlyEarlierOpening {name} {key} {world} {error} {value} {owner} {run} one other strict =
  forbid (o19PrefixGapByCount (prefixToBlockOpening one) (traceBeforeBlock other) run
    (replace {p = O19TracePrefix (prefixToBlockOpening one)} (r236LocatedNativeSplit one)
      (o19PrefixAppended (prefixToBlockOpening one) (appendTransitions (blockBody one) (traceAfterBlock one))))
    (Builtin.snd (o19LocatedBlockPrefixes other))
    (replace {p = \n => LTE n (transitionCount (traceBeforeBlock other))} (sym (r236OpeningCount one)) strict))
  where
    0 forbid : O19PrefixGap name key world error value (prefixToBlockOpening one) (traceBeforeBlock other) -> Void
    forbid gap = o19NoLifecycleWordMember owner (traceBeforeBlock other) (noEarlierLifecycle other) (LBegin owner)
      (replace {p = Elem (LBegin owner)}
        (trans (sym (o19ActionWordAppend (prefixToBlockOpening one) (prefixGapTrace gap)))
          (cong o19ActionWord (prefixGapExact gap)))
        (Builtin.fst (o19ElemAppendInjections (o19ActionWord (prefixToBlockOpening one)) (o19ActionWord (prefixGapTrace gap)))
          (r236BeginInOpeningPrefix one))) Refl Refl

||| First-opening positions are unique for one actor on one native run.
export
0 r236SameOpeningCount :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
  (one, other : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner run) ->
  transitionCount (traceBeforeBlock one) = transitionCount (traceBeforeBlock other)
r236SameOpeningCount one other =
  decide (transitionCount (traceBeforeBlock one)) (transitionCount (traceBeforeBlock other))
    (r236NoStrictlyEarlierOpening one other) (r236NoStrictlyEarlierOpening other one)
    (cmp (transitionCount (traceBeforeBlock one)) (transitionCount (traceBeforeBlock other)))
  where
    0 strictPlus : (n, spare : Nat) -> LT n (n + S spare)
    strictPlus n spare = replace {p = LTE (S n)} (plusSuccRightSucc n spare) (LTESucc (lteAddRight {m = spare} n))

    0 decide : (m, n : Nat) -> Not (LT m n) -> Not (LT n m) -> CmpNat m n -> m = n
    decide m _ noEarlier _ (CmpLT extra) = void (noEarlier (strictPlus m extra))
    decide _ n _ noLater (CmpGT extra) = void (noLater (strictPlus n extra))
    decide _ _ _ _ CmpEQ = Refl

||| Preserve the literal pre-Begin prefix and pre-state by reading the same
||| cut of the same original run. No other fields are compared.
export
0 r236SamePreOpening :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
  (one, other : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner run) ->
  the (cut : SystemState name key value world error ** Transitions a cut)
    (blockPreStart one ** traceBeforeBlock one) = (blockPreStart other ** traceBeforeBlock other)
r236SamePreOpening {run} one other =
  r236SameNativePrefix run (traceBeforeBlock one)
    (MoreTransitions (beginTransition (blockOpening one)) (appendTransitions (blockBody one) (traceAfterBlock one))) (blockDecomposition one)
    (traceBeforeBlock other)
    (MoreTransitions (beginTransition (blockOpening other)) (appendTransitions (blockBody other) (traceAfterBlock other))) (blockDecomposition other)
    (r236SameOpeningCount one other)

||| With the first Begin and end cut fixed, recover the actual body with
||| both indexed states. The end input refers to the same original tape.
export
0 r236SameBodyAtEndCount :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
  (one, other : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner run) ->
  transitionCount (prefixThroughBlock one) = transitionCount (prefixThroughBlock other) ->
  the (start : SystemState name key value world error ** finish : SystemState name key value world error ** Transitions start finish)
    (blockStart one ** blockEnd one ** blockBody one) = (blockStart other ** blockEnd other ** blockBody other)
r236SameBodyAtEndCount {name} {key} {world} {error} {value} {nameEq} {keyEq} {owner} {a} {z} {run} one other endCut =
  r236SameNativeSlice run (prefixToBlockOpening one) (blockBody one) (traceAfterBlock one) (r236LocatedNativeSplit one)
    (prefixToBlockOpening other) (blockBody other) (traceAfterBlock other) (r236LocatedNativeSplit other) openingCut width
  where
    0 openingCut : transitionCount (prefixToBlockOpening one) = transitionCount (prefixToBlockOpening other)
    openingCut = trans (r236OpeningCount one) (trans (cong S (r236SameOpeningCount one other)) (sym (r236OpeningCount other)))

    0 width : transitionCount (blockBody one) = transitionCount (blockBody other)
    width = plusLeftCancel (transitionCount (prefixToBlockOpening one)) (transitionCount (blockBody one)) (transitionCount (blockBody other))
      (trans (sym (r236NativeAppendCount (prefixToBlockOpening one) (blockBody one)))
        (trans endCut (trans (r236NativeAppendCount (prefixToBlockOpening other) (blockBody other))
          (cong (+ transitionCount (blockBody other)) (sym openingCut)))))
