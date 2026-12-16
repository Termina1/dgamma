module DGamma.L2R62NativeLifecycleOwners

import Data.List
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3

%default total
%unbound_implicits off

||| Read every native lifecycle action, preserving owner order and
||| multiplicity. Orchestration edges are not counted as lifecycle edges.
public export
0 nativeLifecycleOwners : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} ->
  Transitions first last -> List name
nativeLifecycleOwners NoTransitions = []
nativeLifecycleOwners (MoreTransitions step rest) =
  if isLifecycleAction (transitionAction step)
    then actionOwner (transitionAction step) :: nativeLifecycleOwners rest
    else nativeLifecycleOwners rest
