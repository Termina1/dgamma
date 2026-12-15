module DGamma.CP5L3R14EmptyLifecycleCoverage

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| All-name native exclusion gives coverage by the empty support order.
public export
0 l3r14EmptyLifecycleCoverage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  (tape : Transitions first end) -> ((actor : name) -> NoLifecycleBy actor tape) ->
  LifecycleActorsCovered [] tape
l3r14EmptyLifecycleCoverage NoTransitions none = LifecycleActorsCoveredEnd
l3r14EmptyLifecycleCoverage (MoreTransitions edge rest) none =
  read (isLifecycleAction (transitionAction edge)) Refl
    (l3r14EmptyLifecycleCoverage rest (\actor => later actor (none actor)))
  where
    0 later : (actor : name) -> NoLifecycleBy actor (MoreTransitions edge rest) -> NoLifecycleBy actor rest
    later actor (NoLifecycleByStep _ _ _ tail) = tail

    0 read : (observed : Bool) -> isLifecycleAction (transitionAction edge) = observed ->
      LifecycleActorsCovered [] rest -> LifecycleActorsCovered [] (MoreTransitions edge rest)
    read False exact tail = CoveredOrchestrationStep edge rest exact tail
    read True exact tail = case none (transitionActor edge) of
      NoLifecycleByStep _ _ excludes _ => void (excludes exact Refl)
