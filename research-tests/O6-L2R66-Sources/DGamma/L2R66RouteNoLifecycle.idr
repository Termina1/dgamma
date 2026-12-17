module DGamma.L2R66RouteNoLifecycle

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R30ReleaseRoutes

%default total
%unbound_implicits off

||| Native reordered routes contain only orchestration. Read the actual
||| route instead of assigning lifecycle owners to a proposed suffix.
export
0 routeNoLifecycle : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} ->
  {last : SystemState name key value world error} -> (other : name) ->
  (actual : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots last) ->
  NoLifecycleBy other (releaseRouteTrace actual)
routeNoLifecycle {name} {key} {world} {error} {value} {ne} {ke} other (ReleasesDone path) = rootQuiet path
  where
    0 rootQuiet : {initial, final : SystemState name key value world error} ->
      {entries : List (name, Component key value world error)} ->
      (run : RootRoute {name} {key} {world} {error} {value} ne ke entries initial final) ->
      NoLifecycleBy other (rootRouteTrace run)
    rootQuiet RootsDone = NoLifecycleByEnd
    rootQuiet (RootStep actor comp done next) =
      NoLifecycleByStep (Fired ne ke (OInsert actor Root comp) OInsertTag done) (rootRouteTrace next) reject (rootQuiet next)
      where
        0 reject : False = True -> Not (actor = other)
        reject Refl impossible
routeNoLifecycle {ne} {ke} other (ReleaseStep actor done next) =
  NoLifecycleByStep (Fired ne ke (ORemove actor) ORemoveTag done) (releaseRouteTrace next) reject (routeNoLifecycle other next)
  where
    0 reject : False = True -> Not (actor = other)
    reject Refl impossible
