module DGamma.L2R63NativeScheduleRank

import Data.List
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R23ChainWord
import DGamma.L2R62LifeOrderDebt
import DGamma.L2R62NativeLifecycleOwners
import DGamma.L2R63ReadyRootPriority

%default total
%unbound_implicits off

||| Full native-word rank: the caller's lifecycle order, followed by
||| independently specified root priority. Neither is an availability oracle.
public export
0 nativeScheduleRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} ->
  (lifePriority : name -> name -> Bool) -> Transitions first last -> (Nat, Nat)
nativeScheduleRank lifePriority run =
  (lifeOrderDebt lifePriority (nativeLifecycleOwners run), lifeOrderDebt readyRootPriority (chainWord run))
