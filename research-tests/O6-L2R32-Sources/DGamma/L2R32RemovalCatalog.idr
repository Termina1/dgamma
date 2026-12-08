module DGamma.L2R32RemovalCatalog

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R32PrefixCausality
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| All native sibling Remove edges are catalog-silent, regardless of how
||| many are crossed and which keys they release. Only the RootRoute births
||| contribute, with the exact physical offset of the removal segment.
export
0 releaseRouteCatalogAfterRemovals : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} -> {final : SystemState name key value world error} ->
  (reader : DecEq name) -> (keys : DecEq key) -> (comp : Component key value world error) -> (offset : Nat) ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots final) ->
  scanRootCatalog offset (nativeTrailOfChain (releaseRouteTrace route)) = rootSpecCatalog (offset + length children) roots
releaseRouteCatalogAfterRemovals {roots} reader keys comp offset (ReleasesDone tail) =
  trans (fst (rootRouteScans reader keys comp offset 0 tail))
    (cong (\off => rootSpecCatalog off roots) (sym (plusZeroRightNeutral offset)))
releaseRouteCatalogAfterRemovals {roots} reader keys comp offset (ReleaseStep {children} child checked tail) =
  trans (releaseRouteCatalogAfterRemovals reader keys comp (S offset) tail)
    (cong (\off => rootSpecCatalog off roots) (plusSuccRightSucc offset (length children)))

||| Whole inventory: authentic roots from the common prefix, followed by
||| exactly the terminal group. In particular NO earlier-phase obligations
||| can come from the arbitrarily long sibling removal segment.
export
0 nativeCatalogForReleaseSchedule : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {ambient : world} -> {source : Registry name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} ->
  {initial, final : SystemState name key value world error} ->
  (common : Transitions initial (MkSystemState ambient source)) ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots final) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions common (releaseRouteTrace route))) ->
  scanRootCatalog 0 full = scanRootCatalog 0 (nativeTrailOfChain common) ++ rootSpecCatalog (transitionCount common + length children) roots
nativeCatalogForReleaseSchedule ne ke comp common route full =
  trans (catalogOnNativeAppend ne ke comp (nativeTrailOfChain common) (nativeTrailOfChain (releaseRouteTrace route)) full)
    (cong (scanRootCatalog 0 (nativeTrailOfChain common) ++) (releaseRouteCatalogAfterRemovals ne ke comp (transitionCount common) route))
