module DGamma.L2R108ProveChosenRemove

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock
import Data.DPair
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R15NativeControlShapes
import DGamma.L2R108ChosenChildFrame
import DGamma.L2R108ChosenRootFrame

import DGamma.L2R85CheckedRemoveNoChildren
import DGamma.L2R108ChildHeadReads

%default total
%unbound_implicits off

||| Native Remove at the actual reached ordered frame. The old checked
||| edge supplies the original comparison; the predicted target is erased.
export
0 proveChosenRemove : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {root, chosen : name} -> {moving : Component key value world error} ->
  (child : Component key value world error) -> {owner : name} -> (old, oldAfter, current : SystemState name key value world error) ->
  (0 frame : ChosenChildFrame chosen root moving (retireFiber (freshFiber child (ChildOf owner))) old current) ->
  (0 original : checkedApplyAction @{ne} @{ke} (ORemove chosen) old = Just (ORemoveTag, oldAfter)) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  Subset (SystemState name key value world error) (\next =>
    (checkedApplyAction @{ne} @{ke} (ORemove chosen) current = Just (ORemoveTag, next), ChosenRootFrame root moving oldAfter next))
proveChosenRemove {name} {key} {world} {error} {value} ne ke {root} {chosen} {moving} child {owner} old oldAfter current frame original valid =
  Element predicted (positive, removedHeadFrame predicted positive)
  where
    0 row : Fiber name key value world error
    row = retireFiber (freshFiber child (ChildOf owner))

    0 predicted : SystemState name key value world error
    predicted = MkSystemState (worldState current) (deleteBinding @{ne} chosen (registry current))

    0 reads : lookupFiber @{ne} {name} {key} {world} {error} {value} chosen (registry current) = Just row
    reads = snd (childHeadReads ne {root} {chosen} old current frame)

    0 childless : hasChild @{ne} {name} {key} {world} {error} {value} chosen (registry current) = False
    childless = trans (cong scan (cong snapshotBindings (reachedChildHead frame)))
      (trans skipRoot (trans (sym (cong scan (cong snapshotBindings (oldChildHead frame))))
        (checkedRemoveNoChildren ne ke chosen old oldAfter original)))
      where
        0 scan : List (Binding name (FiberAt name key value world error)) -> Bool
        scan = hasChildIn @{ne} {name} {key} {world} {error} {value} chosen

        0 skipRoot : scan (Bind chosen row :: Bind root (freshFiber moving Root) :: childTail frame) = scan (Bind chosen row :: childTail frame)
        skipRoot = Refl

    0 raw : applyAction @{ne} @{ke} (ORemove chosen) current = Just (ORemoveTag, predicted)
    raw = rewrite reads in rewrite childless in Refl

    0 positive : checkedApplyAction @{ne} @{ke} (ORemove chosen) current = Just (ORemoveTag, predicted)
    positive = checkedFromRaw ne ke (ORemove chosen) current predicted ORemoveTag valid raw

    0 removedHeadFrame : (next : SystemState name key value world error) ->
      (0 reached : checkedApplyAction @{ne} @{ke} (ORemove chosen) current = Just (ORemoveTag, next)) ->
      ChosenRootFrame root moving oldAfter next
    removedHeadFrame next reached =
      MkChosenRootFrame (childTail frame)
        (trans oldDeletion (cong (\ambient => MkRuntimeSnapshot ambient (childTail frame)) exactWorld))
        (trans (snapshot current next reached) (trans (cong erase (reachedChildHead frame))
          (trans (cong (MkRuntimeSnapshot (worldState old))
            (deleteEntriesInserted @{ne} {value = FiberAt name key value world error}
              chosen row (Bind root (freshFiber moving Root) :: childTail frame)))
            (cong (\ambient => MkRuntimeSnapshot ambient (Bind root (freshFiber moving Root) :: childTail frame)) exactWorld))))
      where
        0 erase : RuntimeSnapshot name key world error value -> RuntimeSnapshot name key world error value
        erase (MkRuntimeSnapshot ambient rows) = MkRuntimeSnapshot ambient (deleteEntries @{ne} chosen rows)

        0 snapshot : (a, b : SystemState name key value world error) ->
          (0 ran : checkedApplyAction @{ne} @{ke} (ORemove chosen) a = Just (ORemoveTag, b)) ->
          runtimeSnapshot b = erase (runtimeSnapshot a)
        snapshot a b ran = nativeActionShapeSnapshot b ran (nativeRemoveShape ne ke chosen a b ORemoveTag ran)

        0 oldDeletion : runtimeSnapshot oldAfter = MkRuntimeSnapshot (worldState old) (childTail frame)
        oldDeletion = trans (snapshot old oldAfter original) (trans (cong erase (oldChildHead frame))
          (cong (MkRuntimeSnapshot (worldState old))
            (deleteEntriesInserted @{ne} {value = FiberAt name key value world error} chosen row (childTail frame))))

        0 exactWorld : worldState old = worldState oldAfter
        exactWorld = sym (cong snapshotWorld oldDeletion)
