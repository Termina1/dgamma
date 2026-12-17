module DGamma.L2R45RouteFrame

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.Fin
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.CP4DeletionFrameInsert
import DGamma.L2R30ReleaseRoutes

%default total
%unbound_implicits off

||| A genuinely checked root birth writes only its own binding. Inspect
||| the real provision guard and setFresh decision to retain the observed
||| successor and the full foreign cell, including exact lookup failure.
export
0 checkedRootForeignLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (wanted, root : name) ->
  (component : Component key value world error) ->
  (before, after : SystemState name key value world error) ->
  (0 foreign : Not (wanted = root)) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (OInsert root Root component) before = Just (OInsertTag, after)) ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} wanted (registry after) =
  lookupFiber {name} {key} {world} {error} {value} @{ne} wanted (registry before)
checkedRootForeignLookup {name} {key} {world} {error} {value} ne ke wanted root component before after foreign checked =
  guardObserved (provisionsDisjointFrom {name} {key} {world} {error} {value} @{ke} (componentProvisions component)
    (registryFibers {name} {key} {world} {error} {value} (registry before))) Refl
  where
    base : Fiber name key value world error
    base = freshFiber component Root
    0 rawChecked : applyAction @{ne} @{ke} (OInsert root Root component) before = Just (OInsertTag, after)
    rawChecked = checkedActionProjects ne ke (OInsert root Root component) before after OInsertTag checked
    0 guardObserved : (guard : Bool) ->
      (0 agrees : (provisionsDisjointFrom {name} {key} {world} {error} {value} @{ke} (componentProvisions component)
        (registryFibers {name} {key} {world} {error} {value} (registry before))) = guard) ->
      lookupFiber {name} {key} {world} {error} {value} @{ne} wanted (registry after) =
      lookupFiber {name} {key} {world} {error} {value} @{ne} wanted (registry before)
    guardObserved False agrees = void (nothingIsNotJust (trans (sym absent) rawChecked))
      where
        0 absent : applyAction @{ne} @{ke} (OInsert root Root component) before = Nothing
        absent = rewrite agrees in Refl
    guardObserved True agrees = freshObserved (setFresh {key = name} {value = FiberAt name key value world error} @{ne} root base (registry before)) Refl
      where
        0 freshObserved : (answer : Maybe (CoeffectApplied {key = name} {value = FiberAt name key value world error} (registry before))) ->
          (0 seen : setFresh {key = name} {value = FiberAt name key value world error} @{ne} root base (registry before) = answer) ->
          lookupFiber {name} {key} {world} {error} {value} @{ne} wanted (registry after) =
          lookupFiber {name} {key} {world} {error} {value} @{ne} wanted (registry before)
        freshObserved Nothing seen = void (nothingIsNotJust (trans (sym absent) rawChecked))
          where
            0 absent : applyAction @{ne} @{ke} (OInsert root Root component) before = Nothing
            absent = rewrite agrees in rewrite seen in Refl
        freshObserved (Just applied) seen = trans
          (cong (\state => lookupFiber {name} {key} {world} {error} {value} @{ne} wanted (registry state)) (sym successor))
          (trans (cong (lookupFiber {name} {key} {world} {error} {value} @{ne} wanted)
            (setFreshAfter {name} {key} {world} {error} {value} ne root base (registry before) applied seen))
            (lookupInsertOther {key = name} {value = FiberAt name key value world error} @{ne} wanted root foreign base
              (registry before) (setFreshAbsent {name} {key} {world} {error} {value} ne root base (registry before) applied seen)))
          where
            0 rawSuccess : applyAction @{ne} @{ke} (OInsert root Root component) before =
              Just (OInsertTag, MkSystemState (worldState before) (coeffectAfter applied))
            rawSuccess = rewrite agrees in rewrite seen in Refl
            0 successor : MkSystemState (worldState before) (coeffectAfter applied) = after
            successor = cong snd (justInjective (trans (sym rawSuccess) rawChecked))

||| Induct over the exact ordered root spine. No target lookup, root
||| freshness premise, or equation to a separately produced path.
export
0 orderedRootsKeepLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (wanted : name) ->
  {roots : List (name, Component key value world error)} ->
  {before, after : SystemState name key value world error} ->
  (0 foreign : Not (Elem wanted (map fst roots))) ->
  RootRoute {name} {key} {world} {error} {value} ne ke roots before after ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} wanted (registry after) =
  lookupFiber {name} {key} {world} {error} {value} @{ne} wanted (registry before)
orderedRootsKeepLookup ne ke wanted foreign RootsDone = Refl
orderedRootsKeepLookup {name} {key} {world} {error} {value} ne ke wanted foreign
    (RootStep {roots = laterRoots} {source} {middle} root component checked rest) = trans
  (orderedRootsKeepLookup ne ke wanted (\member => foreign (There member)) rest)
  (checkedRootForeignLookup {name} {key} {world} {error} {value} ne ke wanted root component source middle
    (\same => foreign (replace {p = \actor => Elem actor (map fst ((root, component) :: laterRoots))} (sym same) Here)) checked)

||| Pointwise full lookup frame for arbitrary names that are not in the
||| actual release word or root list. Only source-side nonalias is used.
export
0 releasesAndRootsKeepLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (wanted : name) ->
  {ambient : world} -> {source : Registry name key value world error} ->
  {removed : List name} -> {roots : List (name, Component key value world error)} ->
  {after : SystemState name key value world error} ->
  (0 notRemoved : Not (Elem wanted removed)) -> (0 notRoot : Not (Elem wanted (map fst roots))) ->
  ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source removed roots after ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} wanted (registry after) =
  lookupFiber {name} {key} {world} {error} {value} @{ne} wanted source
releasesAndRootsKeepLookup ne ke wanted notRemoved notRoot (ReleasesDone roots) =
  orderedRootsKeepLookup ne ke wanted notRoot roots
releasesAndRootsKeepLookup {name} {key} {world} {error} {value} ne ke wanted notRemoved notRoot
    (ReleaseStep {children = later} {source} removed checked rest) = trans
  (releasesAndRootsKeepLookup ne ke wanted (\member => notRemoved (There member)) notRoot rest)
  (lookupDeleteOther {key = name} {value = FiberAt name key value world error} @{ne} wanted removed
    (\same => notRemoved (replace {p = \actor => Elem actor (removed :: later)} (sym same) Here)) source)
