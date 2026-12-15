module DGamma.L2R75NoRootAcrossSpan

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| An actual root-orchestration edge inside a literal native split defeats
||| a root-free certificate on that span, independently of names, catalog
||| ranks, and phase booleans. This says nothing about reachability of span.
export
0 noRootAcrossSpan : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, next, last : SystemState name key value world error} -> {ne : DecEq name} ->
  (before : Transitions first cut) -> (edge : Transition cut next) -> (after : Transitions next last) ->
  (0 root : RootOrchestrationStep ne edge) ->
  (0 internal : NoRootOrchestration ne (appendTransitions before (MoreTransitions edge after))) -> Void
noRootAcrossSpan NoTransitions edge after root (NoRootOrchestrationStep _ _ notRoot _) = notRoot root
noRootAcrossSpan (MoreTransitions _ rest) edge after root (NoRootOrchestrationStep _ _ _ later) =
  noRootAcrossSpan rest edge after root later
