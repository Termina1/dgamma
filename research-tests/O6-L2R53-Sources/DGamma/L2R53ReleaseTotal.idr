module DGamma.L2R53ReleaseTotal

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R53TotalChecker

%default total
%unbound_implicits off

||| The actual removed actor is absent at its checked successor, and every
||| actual root insert is inactive. No arbitrary foreign active row is used.
public export
0 releaseComponentsTotal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {ambient : world} ->
  {source : Registry name key value world error} -> {children : List name} ->
  {roots : List (name, Component key value world error)} ->
  {end : SystemState name key value world error} ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots end) ->
  TraceComponentsTotal ne ke (releaseRouteTrace route)
releaseComponentsTotal {name} {key} {world} {error} {value} ne ke (ReleasesDone suffix) = rootTotals suffix
  where
  0 rootTotals : {declared : List (name, Component key value world error)} ->
    {before, final : SystemState name key value world error} ->
    (route : RootRoute {name} {key} {world} {error} {value} ne ke declared before final) ->
    TraceComponentsTotal ne ke (rootRouteTrace route)
  rootTotals RootsDone = TraceComponentsTotalEnd
  rootTotals {before} (RootStep {middle} actor comp checked next) =
    TraceComponentsTotalStep (Fired ne ke (OInsert actor Root comp) OInsertTag checked)
      (rootRouteTrace next)
      (checkedActorTableSound ne ke (Fired {before} {afterState = middle} ne ke (OInsert actor Root comp) OInsertTag checked)
        (cong (actorTableTotal ke) (oInsertResultLookup ne ke actor Root comp before middle OInsertTag
          (checkedActionProjects ne ke (OInsert actor Root comp) before middle OInsertTag checked))))
      (rootTotals next)
releaseComponentsTotal {name} {key} {world} {error} {value} ne ke {ambient} {source}
    (ReleaseStep actor checked next) =
  TraceComponentsTotalStep (Fired ne ke (ORemove actor) ORemoveTag checked)
    (releaseRouteTrace next)
    (checkedActorTableSound ne ke
      (Fired {before = MkSystemState ambient source}
        {afterState = MkSystemState ambient (deleteBinding @{ne} actor source)} ne ke (ORemove actor) ORemoveTag checked)
      (cong (actorTableTotal ke) (gone source)))
    (releaseComponentsTotal ne ke next)
  where
  0 gone : (reg : Registry name key value world error) ->
    lookupFiber {name} {key} {value} {world} {error} @{ne} actor
      (deleteBinding {key = name} {value = FiberAt name key value world error} @{ne} actor reg) = Nothing
  gone (MkCoeffectContext entries unique) =
    observe (lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} actor
      (deleteEntries @{ne} actor entries)) Refl
    where
    0 observe : (readback : Maybe (Fiber name key value world error)) ->
      lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} actor
        (deleteEntries @{ne} actor entries) = readback -> readback = Nothing
    observe Nothing _ = Refl
    observe (Just found) atActor = void (deletedKeyNotElem @{ne} actor entries unique
      (lookupJustElem @{ne} actor (deleteEntries @{ne} actor entries) found atActor))
