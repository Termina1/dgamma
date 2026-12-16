module DGamma.L2R98RetiredHeadFrame

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R90ChildRootFrame
import DGamma.L2R93CheckedChildRetireSnapshot
import DGamma.L2R98ChildHeadReads

%default total
%unbound_implicits off

||| Both checked Retires replace the actual shared Child5 at the head;
||| neither changes the order of the rest of the registry.
export
0 retiredHeadFrame : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {root : Nat} -> {moving : Component Bool (\_ => Unit) Unit String} ->
  {child : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (old, oldAfter, current, next : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 frame : ChildRootFrame root moving child old current) ->
  (0 original : checkedApplyAction @{ne} @{ke} (ORetire 5) old = Just (ORetireTag, oldAfter)) ->
  (0 reached : checkedApplyAction @{ne} @{ke} (ORetire 5) current = Just (ORetireTag, next)) ->
  ChildRootFrame root moving (retireFiber child) oldAfter next
retiredHeadFrame ne ke {root} {moving} {child} old oldAfter current next frame original reached =
  MkChildRootFrame (childTail frame)
    (trans originalWrite (trans (cong write (oldChildHead frame))
      (trans (cong (MkRuntimeSnapshot (worldState old)) (replaceHead 5 (childTail frame) (decEq @{ne} 5 5) Refl Refl))
        (cong (\ambient => MkRuntimeSnapshot ambient (Bind 5 (retireFiber child) :: childTail frame)) exactWorld))))
    (trans (checkedChildRetireSnapshot ne ke child current next (snd (childHeadReads ne old current frame)) reached)
      (trans (cong write (reachedChildHead frame))
        (trans (cong (MkRuntimeSnapshot (worldState old))
          (replaceHead 5 (Bind root (freshFiber moving Root) :: childTail frame) (decEq @{ne} 5 5) Refl Refl))
          (cong (\ambient => MkRuntimeSnapshot ambient
            (Bind 5 (retireFiber child) :: Bind root (freshFiber moving Root) :: childTail frame)) exactWorld))))
  where
    0 write : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    write (MkRuntimeSnapshot ambient rows) = MkRuntimeSnapshot ambient (replaceEntries @{ne} 5 (retireFiber child) rows)

    0 replaceHead : (head : Nat) -> (rest : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String))) ->
      (decision : Dec (5 = head)) -> (0 seen : decEq @{ne} 5 head = decision) ->
      (0 same : head = 5) ->
      replaceEntries @{ne} {value = FiberAt Nat Bool (\_ => Unit) Unit String} 5 (retireFiber child) (Bind head child :: rest) =
        Bind 5 (retireFiber child) :: rest
    replaceHead _ _ (Yes Refl) seen _ = rewrite seen in Refl
    replaceHead _ _ (No contra) _ same = void (contra (sym same))

    0 originalWrite : runtimeSnapshot oldAfter = MkRuntimeSnapshot (worldState old)
      (replaceEntries @{ne} 5 (retireFiber child) (bindings (registry old)))
    originalWrite = checkedChildRetireSnapshot ne ke child old oldAfter (fst (childHeadReads ne old current frame)) original

    0 exactWorld : worldState old = worldState oldAfter
    exactWorld = sym (cong snapshotWorld originalWrite)
