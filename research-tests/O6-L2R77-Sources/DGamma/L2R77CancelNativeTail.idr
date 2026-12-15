module DGamma.L2R77CancelNativeTail

import Data.DPair
import Data.Maybe
import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R77UnconsNative

%default total
%unbound_implicits off

||| Cancel a literal right factor once the two prefix counts are equal.
||| Align each pair of heads by a dependent observation, so the recursive
||| call compares tails from the same state and keeps the actual edges.
export
0 cancelNativeTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, mid, last : SystemState name key value world error} ->
  (left, right : Transitions first mid) -> (tail : Transitions mid last) ->
  (0 counts : transitionCount left = transitionCount right) ->
  (0 same : appendTransitions left tail = appendTransitions right tail) -> left = right
cancelNativeTail NoTransitions NoTransitions tail _ _ = Refl
cancelNativeTail NoTransitions (MoreTransitions _ _) tail Refl _ impossible
cancelNativeTail (MoreTransitions _ _) NoTransitions tail Refl _ impossible
cancelNativeTail {name} {key} {world} {error} {value} {first} {mid} {last}
    (MoreTransitions {middle = lm} x xs) (MoreTransitions {middle = rm} y ys) tail counts exact =
  align (rm ** (y, appendTransitions ys tail)) (justInjective (cong unconsNative exact)) ys
    (injective counts) Refl (cancelNativeTail xs)
  where
    0 align : (view : (m : SystemState name key value world error ** (Transition first m, Transitions m last))) ->
      (0 readSame : (lm ** (x, appendTransitions xs tail)) = view) ->
      (other : Transitions (fst view) mid) ->
      (0 c : transitionCount xs = transitionCount other) ->
      (0 rest : snd (snd view) = appendTransitions other tail) ->
      (0 recur : (z : Transitions lm mid) -> (suf : Transitions mid last) ->
        (0 width : transitionCount xs = transitionCount z) ->
        (0 eq : appendTransitions xs suf = appendTransitions z suf) -> xs = z) ->
      MoreTransitions x xs = MoreTransitions (fst (snd view)) other
    align _ Refl other c rest recur = cong (MoreTransitions x) (recur other tail c rest)
