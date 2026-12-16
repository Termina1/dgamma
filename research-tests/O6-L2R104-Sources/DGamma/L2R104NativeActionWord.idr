module DGamma.L2R104NativeActionWord

import Data.List
import DGamma.Calculus
import DGamma.L2R75NativeRequests

%default total
%unbound_implicits off

||| Forget rule tags but retain the full original actions, including the
||| raw names, parents, and component values of both kinds of birth.
public export
nativeActionWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} ->
  Transitions first last -> List (Action name key value world error)
nativeActionWord run = map fst (nativeRequests run)
