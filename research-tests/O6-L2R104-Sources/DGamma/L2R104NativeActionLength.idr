module DGamma.L2R104NativeActionLength

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R75NativeRequests
import DGamma.L2R104NativeActionWord

%default total
%unbound_implicits off

export
0 nativeActionLength : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} -> (run : Transitions first last) ->
  length (nativeActionWord run) = transitionCount run
nativeActionLength NoTransitions = Refl
nativeActionLength (MoreTransitions (Fired ne ke action tag checked) rest) = cong S (nativeActionLength rest)
