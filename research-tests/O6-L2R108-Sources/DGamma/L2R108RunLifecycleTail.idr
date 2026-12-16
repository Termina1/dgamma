module DGamma.L2R108RunLifecycleTail

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R95TransferRegistryAcceptance
import DGamma.L2R108ChosenChildFrame
import DGamma.L2R108ChosenRootFrame
import DGamma.L2R108ProveChosenRetire
import DGamma.L2R108ProveChosenRemove
import DGamma.L2R108TakeExpected

%default total
%unbound_implicits off

||| Trial the real Retire, then one real Remove at that returned state.
export
runLifecycleTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  (0 priorName : DecEq name) -> (0 priorKey : DecEq key) -> (rn, mn : DecEq name) -> (rk, mk : DecEq key) ->
  (owner, chosen, root : name) -> (moving, child : Component key value world error) ->
  (0 old, oldRetired, oldRemoved : SystemState name key value world error) -> (current : SystemState name key value world error) ->
  (0 retireOld : checkedApplyAction @{rn} @{rk} (ORetire chosen) old = Just (ORetireTag, oldRetired)) ->
  (0 removeOld : checkedApplyAction @{mn} @{mk} (ORemove chosen) oldRetired = Just (ORemoveTag, oldRemoved)) ->
  (0 frame : ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) old current) ->
  (0 valid : registryWellFormed @{priorName} @{priorKey} current = True) ->
  (retired : SystemState name key value world error ** Subset (SystemState name key value world error) (\removed =>
    (checkedApplyAction @{rn} @{rk} (ORetire chosen) current = Just (ORetireTag, retired),
     checkedApplyAction @{mn} @{mk} (ORemove chosen) retired = Just (ORemoveTag, removed),
     ChosenRootFrame root moving oldRemoved removed,
     registryWellFormed @{mn} @{mk} removed = True)))
runLifecycleTail priorName priorKey rn mn rk mk owner chosen root moving child
    old oldRetired oldRemoved current retireOld removeOld frame valid =
  case takeExpected rn rk (ORetire chosen) current ORetireTag
      (ChosenChildFrame chosen root moving (retireFiber (freshFiber child (ChildOf owner))) oldRetired)
      (proveChosenRetire rn rk {root} {chosen} {moving} (freshFiber child (ChildOf owner)) old oldRetired current frame retireOld
        (transferRegistryAcceptance priorName rn priorKey rk current valid)) of
    Element retired observed => finish retired (fst observed) (snd observed)
  where
    finish : (retired : SystemState name key value world error) ->
      (0 retireRan : checkedApplyAction @{rn} @{rk} (ORetire chosen) current = Just (ORetireTag, retired)) ->
      (0 retiredFrame : ChosenChildFrame chosen root moving (retireFiber (freshFiber child (ChildOf owner))) oldRetired retired) ->
      (seen : SystemState name key value world error ** Subset (SystemState name key value world error) (\removed =>
        (checkedApplyAction @{rn} @{rk} (ORetire chosen) current = Just (ORetireTag, seen),
         checkedApplyAction @{mn} @{mk} (ORemove chosen) seen = Just (ORemoveTag, removed),
         ChosenRootFrame root moving oldRemoved removed,
         registryWellFormed @{mn} @{mk} removed = True)))
    finish retired retireRan retiredFrame = case takeExpected mn mk (ORemove chosen) retired ORemoveTag
        (ChosenRootFrame root moving oldRemoved)
        (proveChosenRemove mn mk {root} {chosen} {moving} child {owner} oldRetired oldRemoved retired retiredFrame removeOld
          (transferRegistryAcceptance rn mn rk mk retired (checkedActionTargetValid rn rk (ORetire chosen) current retired ORetireTag retireRan))) of
      Element removed observed => (retired ** Element removed (retireRan, fst observed, snd observed,
        checkedActionTargetValid mn mk (ORemove chosen) retired removed ORemoveTag (fst observed)))
