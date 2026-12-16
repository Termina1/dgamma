module DGamma.L2R108WriteUnderChosenFrame

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R14LocalOperations
import DGamma.L2R108ChosenChildFrame

%default total
%unbound_implicits off

||| the owner's observed native writes skip both heads on the reached side
||| and just the child on the original side. The updated tail and ambient
||| remain exact, including when Finish changes the ambient and table.
export
0 ownerWriteUnderNativeChildRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {root, chosen, owner : name} -> (0 notOwner : Not (root = owner)) -> (0 notChild : Not (owner = chosen)) ->
  {moving : Component key value world error} -> {child : Fiber name key value world error} ->
  (0 payload : Fiber name key value world error) -> (0 reachedWorld : world) ->
  (0 old, reached, oldAfter, reachedAfter : SystemState name key value world error) ->
  (0 before : ChosenChildFrame chosen root moving child old reached) ->
  (0 oldWrite : runtimeSnapshot oldAfter = MkRuntimeSnapshot reachedWorld (replaceEntries @{ne} owner payload (bindings (registry old)))) ->
  (0 reachedWrite : runtimeSnapshot reachedAfter = MkRuntimeSnapshot reachedWorld (replaceEntries @{ne} owner payload (bindings (registry reached)))) ->
  ChosenChildFrame chosen root moving child oldAfter reachedAfter
ownerWriteUnderNativeChildRoot {name} {key} {world} {error} {value} ne {root} {chosen} {owner} notOwner notChild {moving} {child} payload reachedWorld old reached oldAfter reachedAfter
    (MkChosenChildFrame rows oldHead reachedHead) oldWrite reachedWrite = MkChosenChildFrame tail
  (trans oldWrite (trans (cong write (cong snapshotBindings oldHead))
    (trans (cong (MkRuntimeSnapshot reachedWorld) (skipChild rows))
      (cong (\ambient => MkRuntimeSnapshot ambient (Bind chosen child :: tail)) worldExact))))
  (trans reachedWrite (trans (cong write (cong snapshotBindings reachedHead))
    (trans (cong (MkRuntimeSnapshot reachedWorld) (trans (skipChild (Bind root (freshFiber moving Root) :: rows))
      (cong (Bind chosen child ::) skipRoot)))
      (cong (\ambient => MkRuntimeSnapshot ambient (Bind chosen child :: Bind root (freshFiber moving Root) :: tail)) worldExact))))
  where
    0 tail : List (Binding name (FiberAt name key value world error))
    tail = replaceEntries @{ne} owner payload rows

    0 write : List (Binding name (FiberAt name key value world error)) -> RuntimeSnapshot name key world error value
    write entries = MkRuntimeSnapshot reachedWorld (replaceEntries @{ne} owner payload entries)

    0 skipHead : (head : name) -> (row : Fiber name key value world error) ->
      (entries : List (Binding name (FiberAt name key value world error))) -> (0 apart : Not (owner = head)) ->
      (decision : Dec (owner = head)) -> (0 read : decEq @{ne} owner head = decision) ->
      replaceEntries @{ne} owner payload (Bind head row :: entries) = Bind head row :: replaceEntries @{ne} owner payload entries
    skipHead head row entries apart (Yes same) read = absurd (apart same)
    skipHead head row entries apart (No _) read = rewrite read in Refl

    0 skipChild : (entries : List (Binding name (FiberAt name key value world error))) ->
      replaceEntries @{ne} owner payload (Bind chosen child :: entries) = Bind chosen child :: replaceEntries @{ne} owner payload entries
    skipChild entries = skipHead chosen child entries notChild (decEq @{ne} owner chosen) Refl

    0 skipRoot : replaceEntries @{ne} owner payload (Bind root (freshFiber moving Root) :: rows) =
      Bind root (freshFiber moving Root) :: tail
    skipRoot = skipHead root (freshFiber moving Root) rows
      (\same => notOwner (sym same)) (decEq @{ne} owner root) Refl

    0 worldExact : reachedWorld = worldState oldAfter
    worldExact = sym (cong snapshotWorld oldWrite)
