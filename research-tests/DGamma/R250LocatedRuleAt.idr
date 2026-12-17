module DGamma.R250LocatedRuleAt

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R250RuleReadAt
import Data.Maybe

%default total
%unbound_implicits off

||| The authentic located split pins both the native action and tag at
||| its physical coordinate, without trusting a cursor counter.
public export
0 r250LocatedRuleAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {action : Action name key value world error} ->
  (tape : Transitions initial final) -> (hit : LocatedActionOccurrence action tape) ->
  r250RuleReadAt (locatedActionOrdinal hit) tape = Just (action, transitionTag (locatedTransition hit))
r250LocatedRuleAt {name} {key} {world} {error} {value} {action} tape
    (MkLocatedActionOccurrence _ _ front edge rest label split) =
  trans (cong (r250RuleReadAt (transitionCount front)) (sym split))
    (trans (under front edge rest) (cong (\request => Just (request, transitionTag edge)) label))
  where
    0 under : {first, point, next, stop : SystemState name key value world error} ->
      (before : Transitions first point) -> (step : Transition point next) -> (after : Transitions next stop) ->
      r250RuleReadAt (transitionCount before) (appendTransitions before (MoreTransitions step after)) =
      Just (transitionAction step, transitionTag step)
    under NoTransitions (Fired ne ke request tag checked) after = Refl
    under (MoreTransitions head tail) step after = under tail step after
