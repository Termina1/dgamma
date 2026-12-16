module DGamma.L2R104NativeActionAppend

import Data.List
import DGamma.Calculus
import DGamma.L2R75NativeRequests
import DGamma.L2R104NativeActionWord

%default total
%unbound_implicits off

export
0 nativeActionAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, cut, last : SystemState name key value world error} ->
  (front : Transitions first cut) -> (tail : Transitions cut last) ->
  nativeActionWord (appendTransitions front tail) = nativeActionWord front ++ nativeActionWord tail
nativeActionAppend NoTransitions tail = Refl
nativeActionAppend (MoreTransitions (Fired ne ke action tag checked) rest) tail =
  cong (action ::) (nativeActionAppend rest tail)
