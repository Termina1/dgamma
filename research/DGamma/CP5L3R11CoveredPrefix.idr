module DGamma.CP5L3R11CoveredPrefix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| Coverage restricts to the genuine left segment of a native tape without
||| changing the support order or recomputing its classifications.
public export
0 l3r11CoveredPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, middle, finalState : SystemState name key value world error} ->
  {order : List name} -> (earlier : Transitions initial middle) -> (later : Transitions middle finalState) ->
  LifecycleActorsCovered order (appendTransitions earlier later) -> LifecycleActorsCovered order earlier
l3r11CoveredPrefix NoTransitions later covered = LifecycleActorsCoveredEnd
l3r11CoveredPrefix (MoreTransitions edge rest) later (CoveredLifecycleStep _ _ lifecycle member coverage) =
  CoveredLifecycleStep edge rest lifecycle member (l3r11CoveredPrefix rest later coverage)
l3r11CoveredPrefix (MoreTransitions edge rest) later (CoveredOrchestrationStep _ _ orchestration coverage) =
  CoveredOrchestrationStep edge rest orchestration (l3r11CoveredPrefix rest later coverage)
