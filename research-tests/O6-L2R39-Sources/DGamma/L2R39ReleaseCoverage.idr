module DGamma.L2R39ReleaseCoverage

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R23ChainWord
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33NativeCoverage
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native routed Removes and attached root births are orchestration,
||| including when the route is the returned one rather than the source.
export
0 releaseRouteCovered : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {0 ambient : world} ->
  {0 source : Registry name key value world error} -> {0 released : List name} ->
  {0 roots : List (name, Component key value world error)} ->
  {0 end : SystemState name key value world error} -> (order : List name) ->
  (run : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source released roots end) ->
  LifecycleActorsCovered order (releaseRouteTrace run)
releaseRouteCovered order (ReleaseStep _ _ rest) =
  CoveredOrchestrationStep _ _ Refl (releaseRouteCovered order rest)
releaseRouteCovered {name} {key} {world} {error} {value} {ne} {ke} order (ReleasesDone tail) = rootsOnly tail
  where
    0 rootsOnly : {0 entries : List (name, Component key value world error)} ->
      {0 first, last : SystemState name key value world error} ->
      (run : RootRoute {name} {key} {world} {error} {value} ne ke entries first last) ->
      LifecycleActorsCovered order (rootRouteTrace run)
    rootsOnly RootsDone = LifecycleActorsCoveredEnd
    rootsOnly (RootStep _ _ _ rest) = CoveredOrchestrationStep _ _ Refl (rootsOnly rest)

||| Coproduct of actual execution segments preserves indexed coverage.
export
0 appendNativeCoverage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, cut, end : SystemState name key value world error} -> {0 order : List name} ->
  {0 past : Transitions first cut} -> {future : Transitions cut end} ->
  (0 eachPast : LifecycleActorsCovered order past) -> (0 eachFuture : LifecycleActorsCovered order future) ->
  LifecycleActorsCovered order (appendTransitions past future)
appendNativeCoverage LifecycleActorsCoveredEnd eachFuture = eachFuture
appendNativeCoverage {future} (CoveredLifecycleStep edge rest life supported later) eachFuture =
  CoveredLifecycleStep edge (appendTransitions rest future) life supported (appendNativeCoverage later eachFuture)
appendNativeCoverage {future} (CoveredOrchestrationStep edge rest nonLife later) eachFuture =
  CoveredOrchestrationStep edge (appendTransitions rest future) nonLife (appendNativeCoverage later eachFuture)

||| The R34 prefix contains the parent's own Begin, Iter, Iter and Finish;
||| neither its three births nor the retiring controls are lifecycle.
export
0 siblingPrefixCovered : {0 order : List Nat} -> (0 parent : Elem (the Nat 0) order) ->
  LifecycleActorsCovered order siblingPrefix
siblingPrefixCovered parent = CoveredOrchestrationStep _ _ Refl
  (CoveredLifecycleStep _ _ Refl parent
   (CoveredOrchestrationStep _ _ Refl
    (CoveredLifecycleStep _ _ Refl parent
     (CoveredOrchestrationStep _ _ Refl
      (CoveredLifecycleStep _ _ Refl parent
       (CoveredOrchestrationStep _ _ Refl
        (CoveredLifecycleStep _ _ Refl parent
         (CoveredOrchestrationStep _ _ Refl
          (CoveredOrchestrationStep _ _ Refl
           LifecycleActorsCoveredEnd)))))))))
