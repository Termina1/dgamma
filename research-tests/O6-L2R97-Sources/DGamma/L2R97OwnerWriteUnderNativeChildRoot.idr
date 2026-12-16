module DGamma.L2R97OwnerWriteUnderNativeChildRoot

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R14LocalOperations
import DGamma.L2R90ChildRootFrame

%default total
%unbound_implicits off

||| Owner2's observed native writes skip both heads on the reached side
||| and just Child5 on the original side. The updated tail and ambient
||| remain exact, including when Finish changes the ambient and table.
export
0 ownerWriteUnderNativeChildRoot : (ne : DecEq Nat) -> {root : Nat} -> (0 notOwner : Not (root = 2)) ->
  {moving : Component Bool (\_ => Unit) Unit String} -> {child : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (0 payload : Fiber Nat Bool (\_ => Unit) Unit String) -> (0 world : Unit) ->
  (0 old, reached, oldAfter, reachedAfter : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 before : ChildRootFrame root moving child old reached) ->
  (0 oldWrite : runtimeSnapshot oldAfter = MkRuntimeSnapshot world (replaceEntries @{ne} 2 payload (bindings (registry old)))) ->
  (0 reachedWrite : runtimeSnapshot reachedAfter = MkRuntimeSnapshot world (replaceEntries @{ne} 2 payload (bindings (registry reached)))) ->
  ChildRootFrame root moving child oldAfter reachedAfter
ownerWriteUnderNativeChildRoot ne {root} notOwner {moving} {child} payload world old reached oldAfter reachedAfter
    (MkChildRootFrame rows oldHead reachedHead) oldWrite reachedWrite = MkChildRootFrame tail
  (trans oldWrite (trans (cong write (cong snapshotBindings oldHead))
    (trans (cong (MkRuntimeSnapshot world) (skipChild rows))
      (cong (\ambient => MkRuntimeSnapshot ambient (Bind 5 child :: tail)) worldExact))))
  (trans reachedWrite (trans (cong write (cong snapshotBindings reachedHead))
    (trans (cong (MkRuntimeSnapshot world) (trans (skipChild (Bind root (freshFiber moving Root) :: rows))
      (cong (Bind 5 child ::) skipRoot)))
      (cong (\ambient => MkRuntimeSnapshot ambient (Bind 5 child :: Bind root (freshFiber moving Root) :: tail)) worldExact))))
  where
    0 tail : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String))
    tail = replaceEntries @{ne} 2 payload rows

    0 write : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String)) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    write entries = MkRuntimeSnapshot world (replaceEntries @{ne} 2 payload entries)

    0 skipChild : (entries : List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String))) ->
      replaceEntries @{ne} 2 payload (Bind 5 child :: entries) = Bind 5 child :: replaceEntries @{ne} 2 payload entries
    skipChild entries = localReplaceFreshHead ne 2 5 payload child entries (\Refl impossible) (decEq @{ne} 2 5) Refl

    0 skipRoot : replaceEntries @{ne} 2 payload (Bind root (freshFiber moving Root) :: rows) =
      Bind root (freshFiber moving Root) :: tail
    skipRoot = localReplaceFreshHead ne 2 root payload (freshFiber moving Root) rows
      (\same => notOwner (sym same)) (decEq @{ne} 2 root) Refl

    0 worldExact : world = worldState oldAfter
    worldExact = sym (cong snapshotWorld oldWrite)
