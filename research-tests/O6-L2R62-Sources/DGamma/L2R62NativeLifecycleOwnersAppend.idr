module DGamma.L2R62NativeLifecycleOwnersAppend

import Data.List
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R62NativeLifecycleOwners

%default total
%unbound_implicits off

||| Account for the exact common native prefix in the full owner word.
export
0 nativeLifecycleOwnersAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, cut, last : SystemState name key value world error} ->
  (past : Transitions first cut) -> (tail : Transitions cut last) ->
  nativeLifecycleOwners (appendTransitions past tail) = nativeLifecycleOwners past ++ nativeLifecycleOwners tail
nativeLifecycleOwnersAppend NoTransitions tail = Refl
nativeLifecycleOwnersAppend (MoreTransitions step rest) tail = observed
  (isLifecycleAction (transitionAction step)) Refl (nativeLifecycleOwnersAppend rest tail)
  where
    0 observed : (flag : Bool) -> (0 readFlag : isLifecycleAction (transitionAction step) = flag) ->
      (0 rec : nativeLifecycleOwners (appendTransitions rest tail) = nativeLifecycleOwners rest ++ nativeLifecycleOwners tail) ->
      nativeLifecycleOwners (appendTransitions (MoreTransitions step rest) tail) =
        nativeLifecycleOwners (MoreTransitions step rest) ++ nativeLifecycleOwners tail
    observed False readFlag rec = rewrite readFlag in rec
    observed True readFlag rec = rewrite readFlag in cong (actionOwner (transitionAction step) ::) rec
