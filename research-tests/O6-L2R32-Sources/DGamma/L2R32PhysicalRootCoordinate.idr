module DGamma.L2R32PhysicalRootCoordinate

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R18ReleaseInterval
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R32PhysicalCuts
import Data.DPair
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Export the physical ordinal equation as well as both native splits.
||| The between trace ends at precisely the matched occurrence's source.
export
0 physicalRootCoordinate : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {roots : List (name, Component key value world error)} ->
  {initial, pivot, final : SystemState name key value world error} ->
  (past : Transitions initial pivot) -> (rootsTail : RootRoute {name} {key} {world} {error} {value} ne ke roots pivot final) ->
  {root : name} -> {comp : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) (appendTransitions past (rootRouteTrace rootsTail))) ->
  (0 atOrAfter : LTE (transitionCount past) (locatedActionOrdinal birth)) ->
  (located : NativeSuffixLocation name key world error value past (rootRouteTrace rootsTail) birth **
    locatedActionOrdinal birth = transitionCount past + transitionCount (between located))
physicalRootCoordinate past rootsTail birth atOrAfter =
  case nativeLocationInSuffix past (rootRouteTrace rootsTail) birth atOrAfter of
    MkNativeSuffixLocation middle exact suffix => (MkNativeSuffixLocation middle exact suffix **
      trans (sym (cong transitionCount exact)) (releaseAppendCount past middle))
