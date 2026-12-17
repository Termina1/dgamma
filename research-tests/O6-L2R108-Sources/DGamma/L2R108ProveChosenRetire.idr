module DGamma.L2R108ProveChosenRetire

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock
import Data.DPair
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R108ChosenChildFrame
import DGamma.L2R108ChildRetireSnapshot
import DGamma.L2R108ChildHeadReads

%default total
%unbound_implicits off

||| Native Retire at the actual reached ordered frame. The old checked
||| edge supplies the original comparison; the predicted target is erased.
export
0 proveChosenRetire : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {root, chosen : name} -> {moving : Component key value world error} ->
  (row : Fiber name key value world error) -> (old, oldAfter, current : SystemState name key value world error) ->
  (0 frame : ChosenChildFrame chosen root moving row old current) ->
  (0 original : checkedApplyAction @{ne} @{ke} (ORetire chosen) old = Just (ORetireTag, oldAfter)) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  Subset (SystemState name key value world error) (\next =>
    (checkedApplyAction @{ne} @{ke} (ORetire chosen) current = Just (ORetireTag, next), ChosenChildFrame chosen root moving (retireFiber row) oldAfter next))
proveChosenRetire {name} {key} {world} {error} {value} ne ke {root} {chosen} {moving} row old oldAfter current frame original valid =
  Element predicted (positive, retiredHeadFrame predicted positive)
  where
    0 predicted : SystemState name key value world error
    predicted = MkSystemState (worldState current) (replaceBinding @{ne} chosen (retireFiber row) (registry current))

    0 reads : lookupFiber @{ne} {name} {key} {world} {error} {value} chosen (registry current) = Just row
    reads = snd (childHeadReads ne {root} {chosen} old current frame)

    0 raw : applyAction @{ne} @{ke} (ORetire chosen) current = Just (ORetireTag, predicted)
    raw = rewrite reads in Refl

    0 positive : checkedApplyAction @{ne} @{ke} (ORetire chosen) current = Just (ORetireTag, predicted)
    positive = checkedFromRaw ne ke (ORetire chosen) current predicted ORetireTag valid raw

    0 retiredHeadFrame : (next : SystemState name key value world error) ->
      (0 reached : checkedApplyAction @{ne} @{ke} (ORetire chosen) current = Just (ORetireTag, next)) ->
      ChosenChildFrame chosen root moving (retireFiber row) oldAfter next
    retiredHeadFrame next reached =
      MkChosenChildFrame (childTail frame)
        (trans originalWrite (trans (cong write (oldChildHead frame))
          (trans (cong (MkRuntimeSnapshot (worldState old)) (replaceHead chosen (childTail frame) (decEq @{ne} chosen chosen) Refl Refl))
            (cong (\ambient => MkRuntimeSnapshot ambient (Bind chosen (retireFiber row) :: childTail frame)) exactWorld))))
        (trans (checkedChildRetireSnapshot ne ke chosen row current next (snd (childHeadReads ne {root} {chosen} old current frame)) reached)
          (trans (cong write (reachedChildHead frame))
            (trans (cong (MkRuntimeSnapshot (worldState old))
              (replaceHead chosen (Bind root (freshFiber moving Root) :: childTail frame) (decEq @{ne} chosen chosen) Refl Refl))
              (cong (\ambient => MkRuntimeSnapshot ambient
                (Bind chosen (retireFiber row) :: Bind root (freshFiber moving Root) :: childTail frame)) exactWorld))))
      where
        0 write : RuntimeSnapshot name key world error value -> RuntimeSnapshot name key world error value
        write (MkRuntimeSnapshot ambient rows) = MkRuntimeSnapshot ambient (replaceEntries @{ne} chosen (retireFiber row) rows)

        0 replaceHead : (head : name) -> (rest : List (Binding name (FiberAt name key value world error))) ->
          (decision : Dec (chosen = head)) -> (0 seen : decEq @{ne} chosen head = decision) ->
          (0 same : head = chosen) ->
          replaceEntries @{ne} {value = FiberAt name key value world error} chosen (retireFiber row) (Bind head row :: rest) =
            Bind chosen (retireFiber row) :: rest
        replaceHead _ _ (Yes Refl) seen _ = rewrite seen in Refl
        replaceHead _ _ (No contra) _ same = void (contra (sym same))

        0 originalWrite : runtimeSnapshot oldAfter = MkRuntimeSnapshot (worldState old)
          (replaceEntries @{ne} chosen (retireFiber row) (bindings (registry old)))
        originalWrite = checkedChildRetireSnapshot ne ke chosen row old oldAfter (fst (childHeadReads ne {root} {chosen} old current frame)) original

        0 exactWorld : worldState old = worldState oldAfter
        exactWorld = sym (cong snapshotWorld originalWrite)
