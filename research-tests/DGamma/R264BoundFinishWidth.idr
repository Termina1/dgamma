module DGamma.R264BoundFinishWidth

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R261AdvancePrefix
import Data.List
import Data.Nat

%default total
%unbound_implicits off

||| A prefix of checked Iter/Finish cells cannot enter a lifecycle-free
||| suffix. At the join, either possible observed advance contradicts
||| the exact suffix head, not an abstract word count.
public export
0 r264BoundFinishWidth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner : name} -> {first, boundary, final : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  (core : Transitions first boundary) -> (bundle : Transitions boundary final) ->
  ({before, afterState : SystemState name key value world error} ->
    (edge : Transition before afterState) -> OccursIn edge bundle ->
    isLifecycleAction (transitionAction edge) = False) ->
  R261AdvancePrefix owner (appendTransitions core bundle) word ->
  LTE (length word) (transitionCount core)
r264BoundFinishWidth NoTransitions (MoreTransitions edge _) safe (R261PrefixFinish _ _ exact _) =
  case trans (sym (safe edge OccursHere)) (cong isLifecycleAction exact) of Refl impossible
r264BoundFinishWidth NoTransitions (MoreTransitions edge _) safe (R261PrefixIter _ _ exact _ _) =
  case trans (sym (safe edge OccursHere)) (cong isLifecycleAction exact) of Refl impossible
r264BoundFinishWidth (MoreTransitions _ _) bundle safe (R261PrefixFinish _ _ _ _) = LTESucc LTEZero
r264BoundFinishWidth (MoreTransitions _ rest) bundle safe (R261PrefixIter _ _ _ _ leading) =
  LTESucc (r264BoundFinishWidth rest bundle safe leading)
