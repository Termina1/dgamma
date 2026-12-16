module DGamma.L2R64RootFromFresh

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP5RankedEarlyApplicabilitySpike

%default total
%unbound_implicits off

||| Produce the native root birth from the real provision decision and
||| observed setFresh result. Preserve the actual reached owner row, with
||| no evaluator check against an independently pre-built endpoint.
export
0 rootFromFresh : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) ->
  (comp : Component key value world error) -> (before : SystemState name key value world error) ->
  (0 valid : registryWellFormed @{ne} @{ke} before = True) ->
  (0 free : provisionsDisjointFrom {name} {key} {value} {world} {error} @{ke} (componentProvisions comp)
    (registryFibers {name} {key} {value} {world} {error} (registry before)) = True) ->
  (applied : CoeffectApplied {key = name} {value = FiberAt name key value world error} (registry before)) ->
  (0 observed : setFresh @{ne} root (freshFiber comp Root) (registry before) = Just applied) ->
  (birth : CheckedEarlyApplication name key world error value ne ke before (OInsert root Root comp) OInsertTag **
    lookupFiber {name} {key} {value} {world} {error} @{ne} root (registry (earlyApplicationFinal birth)) = Just (freshFiber comp Root))
rootFromFresh {name} {key} {world} {error} {value} ne ke root comp before valid free applied observed =
  (MkCheckedEarlyApplication reached (checkedFromRaw ne ke (OInsert root Root comp) before reached OInsertTag valid raw) ** found)
  where
    reached : SystemState name key value world error
    reached = MkSystemState (worldState before) (coeffectAfter applied)

    0 raw : applyAction @{ne} @{ke} (OInsert root Root comp) before = Just (OInsertTag, reached)
    raw = rewrite free in rewrite observed in Refl

    0 absent : lookupFiber {name} {key} {value} {world} {error} @{ne} root (registry before) = Nothing
    absent = setFreshAbsent {name} {key} {world} {error} {value} ne root (freshFiber comp Root) (registry before) applied observed

    0 found : lookupFiber {name} {key} {value} {world} {error} @{ne} root (registry reached) = Just (freshFiber comp Root)
    found = trans (cong (lookupFiber {name} {key} {value} {world} {error} @{ne} root)
      (setFreshAfter {name} {key} {world} {error} {value} ne root (freshFiber comp Root) (registry before) applied observed))
      (lookupInserted @{ne} root (freshFiber comp Root) (registry before) absent)
