module DGamma.L2R90ChildRootActorWrite

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R14LocalOperations
import DGamma.L2R90ChildRootFrame

%default total
%unbound_implicits off

||| Owner 2's native replacement skips the shared Child5 head and then
||| the foreign Root. Inputs are ordered observations of actual writes;
||| the new world may be the value returned by an effectful Finish.
export
0 childRootActorWrite : {root : Nat} -> (0 notOwner : Not (root = 2)) ->
  {comp : Component Bool (\_ => Unit) Unit String} -> {child : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (payload : Fiber Nat Bool (\_ => Unit) Unit String) -> (world : Unit) ->
  (old, current, oldAfter, currentAfter : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 before : ChildRootFrame root comp child old current) ->
  (0 oldWrite : runtimeSnapshot oldAfter = MkRuntimeSnapshot world
    (replaceEntries @{fst fixtureDictionaries} 2 payload (bindings (registry old)))) ->
  (0 newWrite : runtimeSnapshot currentAfter = MkRuntimeSnapshot world
    (replaceEntries @{fst fixtureDictionaries} 2 payload (bindings (registry current)))) ->
  ChildRootFrame root comp child oldAfter currentAfter
childRootActorWrite {root} notOwner {comp} {child} payload world old current oldAfter currentAfter
    (MkChildRootFrame rows oldHead currentHead) oldWrite newWrite =
  MkChildRootFrame tail
    (trans oldWrite (trans (cong write (cong snapshotBindings oldHead))
      (cong (\w => MkRuntimeSnapshot w (Bind 5 child :: tail)) (sym (cong snapshotWorld oldWrite)))))
    (trans newWrite (trans (cong write (cong snapshotBindings currentHead))
      (trans (cong (\trailing => MkRuntimeSnapshot world (Bind 5 child :: trailing))
        (localReplaceFreshHead (fst fixtureDictionaries) 2 root payload (freshFiber comp Root) rows
          (\same => notOwner (sym same)) (decEq @{fst fixtureDictionaries} 2 root) Refl))
        (cong (\w => MkRuntimeSnapshot w (Bind 5 child :: Bind root (freshFiber comp Root) :: tail))
          (sym (cong snapshotWorld oldWrite))))))
  where
    tail : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String))
    tail = replaceEntries @{fst fixtureDictionaries} 2 payload rows

    write : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    write entries = MkRuntimeSnapshot world (replaceEntries @{fst fixtureDictionaries} 2 payload entries)
