module DGamma.L2R98RemovedHeadFrame

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R15NativeControlShapes
import DGamma.L2R90ChildRootFrame
import DGamma.L2R98RootOnlyFrame

%default total
%unbound_implicits off

||| Read the two actual deletions using their original Remove decisions.
||| The shared child head goes away on both legs; the root stays in front
||| of precisely the original remaining order.
export
0 removedHeadFrame : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {root : Nat} -> {moving : Component Bool (\_ => Unit) Unit String} ->
  {row : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (old, oldAfter, current, next : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 before : ChildRootFrame root moving row old current) ->
  (0 original : checkedApplyAction @{ne} @{ke} (ORemove 5) old = Just (ORemoveTag, oldAfter)) ->
  (0 reached : checkedApplyAction @{ne} @{ke} (ORemove 5) current = Just (ORemoveTag, next)) ->
  RootOnlyFrame root moving oldAfter next
removedHeadFrame ne ke {root} {moving} {row} old oldAfter current next before original reached =
  MkRootOnlyFrame (childTail before)
    (trans oldDeletion (cong (\ambient => MkRuntimeSnapshot ambient (childTail before)) exactWorld))
    (trans (snapshot current next reached) (trans (cong erase (reachedChildHead before))
      (trans (cong (MkRuntimeSnapshot (worldState old))
        (deleteEntriesInserted @{ne} {value = FiberAt Nat Bool (\_ => Unit) Unit String}
          5 row (Bind root (freshFiber moving Root) :: childTail before)))
        (cong (\ambient => MkRuntimeSnapshot ambient (Bind root (freshFiber moving Root) :: childTail before)) exactWorld))))
  where
    0 erase : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    erase (MkRuntimeSnapshot ambient rows) = MkRuntimeSnapshot ambient (deleteEntries @{ne} 5 rows)

    0 snapshot : (a, b : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 ran : checkedApplyAction @{ne} @{ke} (ORemove 5) a = Just (ORemoveTag, b)) ->
      runtimeSnapshot b = erase (runtimeSnapshot a)
    snapshot a b ran = nativeActionShapeSnapshot b ran (nativeRemoveShape ne ke 5 a b ORemoveTag ran)

    0 oldDeletion : runtimeSnapshot oldAfter = MkRuntimeSnapshot (worldState old) (childTail before)
    oldDeletion = trans (snapshot old oldAfter original) (trans (cong erase (oldChildHead before))
      (cong (MkRuntimeSnapshot (worldState old))
        (deleteEntriesInserted @{ne} {value = FiberAt Nat Bool (\_ => Unit) Unit String} 5 row (childTail before))))

    0 exactWorld : worldState old = worldState oldAfter
    exactWorld = sym (cong snapshotWorld oldDeletion)
