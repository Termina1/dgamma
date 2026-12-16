module DGamma.L2R62RouteLifecycleOwnersEmpty

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R62NativeLifecycleOwners

%default total
%unbound_implicits off

||| The actual physical route contributes no lifecycle owner: native
||| Removes and Root Inserts remain orchestration, not invisible steps.
export
0 routeLifecycleOwnersEmpty : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {cells : Registry name key value world error} ->
  {0 children : List name} -> {0 roots : List (name, Component key value world error)} ->
  {0 last : SystemState name key value world error} ->
  (run : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient cells children roots last) ->
  nativeLifecycleOwners (releaseRouteTrace run) = []
routeLifecycleOwnersEmpty (ReleaseStep _ _ rest) = routeLifecycleOwnersEmpty rest
routeLifecycleOwnersEmpty (ReleasesDone roots) = rootsOnly roots
  where
    0 rootsOnly : {0 catalog : List (name, Component key value world error)} ->
      {0 first, final : SystemState name key value world error} ->
      (route : RootRoute ne ke catalog first final) -> nativeLifecycleOwners (rootRouteTrace route) = []
    rootsOnly RootsDone = Refl
    rootsOnly (RootStep _ _ _ further) = rootsOnly further
