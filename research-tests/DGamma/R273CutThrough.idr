module DGamma.R273CutThrough

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R236NativeTape
import DGamma.R268CutAt
import DGamma.R268JoinCuts
import DGamma.R268JoinTail
import DGamma.R268NativeCut
import DGamma.R268SameCutTail
import DGamma.R273AdditiveGap

%default total
%unbound_implicits off

||| Read the literal interval between two existing native cuts. The end
||| equality carries the state and entire residual tape of the second cut.
public export
0 r273CutThrough : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {lo, hi : Nat} -> (first : R268NativeCut tape lo) -> (last : R268NativeCut tape hi) -> LTE lo hi ->
  (width : Nat ** inner : R268NativeCut (cutBack first) width **
    (lo + width = hi,
     the (state : SystemState name key value world error ** Transitions state final)
       (cutState inner ** cutBack inner) = (cutState last ** cutBack last)))
r273CutThrough {lo} {hi} {tape} first last ordered = case r273AdditiveGap lo hi ordered of
  (width ** atEnd) => seal width atEnd (r268CutAt (cutBack first) width (fits width atEnd))
  where
    0 cancel : (frontWidth, x, y : Nat) -> LTE (frontWidth + x) (frontWidth + y) -> LTE x y
    cancel Z x y below = below
    cancel (S frontWidth) x y (LTESucc below) = cancel frontWidth x y below

    0 fits : (width : Nat) -> lo + width = hi -> LTE width (transitionCount (cutBack first))
    fits width atEnd = cancel lo width (transitionCount (cutBack first))
      (replace {p = LTE (lo + width)}
        (trans (sym (cutExactCount first)) (cong (\count => count + transitionCount (cutBack first)) (cutWidth first)))
        (replace {p = \at => LTE at (transitionCount tape)} (sym atEnd)
          (replace {p = \at => LTE at (transitionCount tape)} (cutWidth last)
            (replace {p = LTE (transitionCount (cutFront last))} (cutExactCount last)
              (lteAddRight (transitionCount (cutFront last)))))))
      where
        0 cutExactCount : {at : Nat} -> (cut : R268NativeCut tape at) ->
          transitionCount (cutFront cut) + transitionCount (cutBack cut) = transitionCount tape
        cutExactCount cut = trans (sym (r236NativeAppendCount (cutFront cut) (cutBack cut))) (cong transitionCount (cutExact cut))

    0 seal : (width : Nat) -> lo + width = hi -> (inner : R268NativeCut (cutBack first) width) ->
      (width : Nat ** inner : R268NativeCut (cutBack first) width **
        (lo + width = hi,
         the (state : SystemState name key value world error ** Transitions state final)
           (cutState inner ** cutBack inner) = (cutState last ** cutBack last)))
    seal width atEnd inner = (width ** inner ** (atEnd,
      trans (sym (r268JoinTail first inner)) (r268SameCutTail (r268JoinCuts first inner) last atEnd)))
