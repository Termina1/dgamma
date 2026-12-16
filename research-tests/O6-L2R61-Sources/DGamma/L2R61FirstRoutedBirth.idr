module DGamma.L2R61FirstRoutedBirth

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R32NativeBarriers

%default total
%unbound_implicits off

||| First stored RootRoute step: expose the exact birth on the whole tape,
||| including its actual source freshness and declaration availability.
||| Earliestness would additionally need a no-earlier-cut argument.
export
0 firstRoutedBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) ->
  (comp : Component key value world error) ->
  {initial, boundary, routed, final : SystemState name key value world error} ->
  (past : Transitions initial boundary) -> {later : List (name, Component key value world error)} ->
  (route : RootRoute ne ke ((root, comp) :: later) boundary routed) ->
  (extra : Transitions routed final) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp)
    (appendTransitions (appendTransitions past (rootRouteTrace route)) extra) **
    (DGamma.CP3.rootDeclaredProvisionsFree name key world error value ke comp (actionBeforeState birth) = True,
     lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry (actionBeforeState birth)) = Nothing,
     locatedActionOrdinal birth = transitionCount past))
firstRoutedBirth ne ke root comp {boundary} past (RootStep {middle} _ _ checked tail) extra =
  case nativeProductionRootGuard ne ke root comp boundary middle OInsertTag checked of
    (free, absent) => (MkLocatedActionOccurrence boundary middle past
      (Fired ne ke (OInsert root Root comp) OInsertTag checked) (appendTransitions (rootRouteTrace tail) extra)
      Refl (sym (appendTransitionsAssociative past
        (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag checked) (rootRouteTrace tail)) extra)) **
      (free, absent, Refl))
