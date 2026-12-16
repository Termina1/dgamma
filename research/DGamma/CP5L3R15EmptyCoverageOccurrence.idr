module DGamma.CP5L3R15EmptyCoverageOccurrence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List.Elem

%default total
%unbound_implicits off

||| Empty lifecycle coverage rules out a lifecycle action at its own
||| indexed occurrence, including behind arbitrary orchestration steps.
public export
0 l3r15EmptyCoverageOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  {action : Action name key value world error} ->
  LifecycleActorsCovered [] trace ->
  (occurred : LocatedActionOccurrence action trace) -> isLifecycleAction action = True -> Void
l3r15EmptyCoverageOccurrence covered (MkLocatedActionOccurrence _ _ earlier edge suffix exact split) lifecycle =
  atEdge earlier edge suffix (trans (cong isLifecycleAction exact) lifecycle)
    (replace {p = LifecycleActorsCovered []} (sym split) covered)
  where
    0 atEdge : {first, before, afterState, end : SystemState name key value world error} ->
      (earlier : Transitions first before) -> (edge : Transition before afterState) ->
      (suffix : Transitions afterState end) -> isLifecycleAction (transitionAction edge) = True ->
      LifecycleActorsCovered [] (appendTransitions earlier (MoreTransitions edge suffix)) -> Void
    atEdge NoTransitions _ _ _ (CoveredLifecycleStep _ _ _ member _) = absurd member
    atEdge (MoreTransitions _ _) _ _ _ (CoveredLifecycleStep _ _ _ member _) = absurd member
    atEdge NoTransitions _ _ yes (CoveredOrchestrationStep _ _ no _) = case trans (sym no) yes of Refl impossible
    atEdge (MoreTransitions _ rest) edge suffix yes (CoveredOrchestrationStep _ _ _ later) =
      atEdge rest edge suffix yes later
