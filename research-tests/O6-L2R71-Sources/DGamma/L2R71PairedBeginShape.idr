module DGamma.L2R71PairedBeginShape

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignLifecycleBegin
import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R18LifecycleShapes

%default total
%unbound_implicits off

||| Invert the actual old checked Begin. The same row and target-view scan
||| on the other source yield one begun payload, not two related payloads.
||| The other checked edge is itself an input; no registry equality is used.
export
0 pairedBeginShape : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (oldWorld, newWorld : world) -> (oldCells, newCells : Registry name key value world error) ->
  (owner : Fiber name key value world error) ->
  (0 oldFound : lookupFiber @{ne} actor oldCells = Just owner) ->
  (0 newFound : lookupFiber @{ne} actor newCells = Just owner) ->
  (0 targetFrame : targetFiber @{ne} @{ke} owner newCells = targetFiber @{ne} @{ke} owner oldCells) ->
  (oldEnd, newEnd : SystemState name key value world error) ->
  (0 oldChecked : checkedApplyAction @{ne} @{ke} (LBegin actor) (MkSystemState oldWorld oldCells) = Just (LBeginTag, oldEnd)) ->
  (0 newChecked : checkedApplyAction @{ne} @{ke} (LBegin actor) (MkSystemState newWorld newCells) = Just (LBeginTag, newEnd)) ->
  (begun : Fiber name key value world error **
    (NativeActionShape name key world error value ne ke (LBegin actor) (MkSystemState oldWorld oldCells) LBeginTag
       (MkRuntimeSnapshot oldWorld (replaceEntries @{ne} actor begun (bindings oldCells))),
     NativeActionShape name key world error value ne ke (LBegin actor) (MkSystemState newWorld newCells) LBeginTag
       (MkRuntimeSnapshot newWorld (replaceEntries @{ne} actor begun (bindings newCells)))))
pairedBeginShape {name} {key} {world} {error} {value} ne ke actor oldWorld newWorld oldCells newCells owner oldFound newFound
    targetFrame oldEnd newEnd oldChecked newChecked =
  case foreignBeginPlanView ne ke actor oldWorld oldCells owner oldFound LBeginTag oldEnd
    (checkedActionProjects ne ke (LBegin actor) (MkSystemState oldWorld oldCells) oldEnd LBeginTag oldChecked) of
    MkForeignBeginPlanView {component} {parent} {table} view ownerShape targetRead _ _ =>
      case ownerShape of
        Refl =>
          (MkFiber component parent False table (Reloading (componentProgram component) id view) **
            (nativeReplacementFromRaw ne ke actor (LBegin actor) LBeginTag (MkSystemState oldWorld oldCells) oldEnd
              (MkFiber component parent False table (Reloading (componentProgram component) id view)) oldChecked
              (nativeBeginRawAtFound ne ke actor (MkSystemState oldWorld oldCells)
                (MkFiber component parent False table (Inactive Nothing)) view oldFound Refl targetRead),
             nativeReplacementFromRaw ne ke actor (LBegin actor) LBeginTag (MkSystemState newWorld newCells) newEnd
              (MkFiber component parent False table (Reloading (componentProgram component) id view)) newChecked
              (nativeBeginRawAtFound ne ke actor (MkSystemState newWorld newCells)
                (MkFiber component parent False table (Inactive Nothing)) view newFound Refl (trans targetFrame targetRead))))
