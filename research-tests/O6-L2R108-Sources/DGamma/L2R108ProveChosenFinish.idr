module DGamma.L2R108ProveChosenFinish

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4RuntimeBindings
import DGamma.L2R15OperationSnapshots
import DGamma.L2R18LifecycleShapes
import DGamma.L2R71FinishPlan
import DGamma.L2R108ChosenChildFrame
import DGamma.L2R108CommittedUnderChosenFrame
import DGamma.L2R108LookupUnderChosenFrame
import DGamma.L2R71NativeFinishPlan
import DGamma.L2R108WriteUnderChosenFrame
import DGamma.L2R108TargetUnderChosenFrame

%default total
%unbound_implicits off

||| Both native Finish plans replay under the real ordered frame. The
||| effect case transports the original callback equation via equality of
||| its actual inputs, not via a second runtime evaluation or callback cast.
export
0 proveChosenFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, chosen, root : name) ->
  (moving, child : Component key value world error) ->
  (0 old, oldAfter, current : SystemState name key value world error) ->
  (0 row : Fiber name key value world error) ->
  (0 notOwner : Not (root = owner)) -> (0 notChild : Not (root = chosen)) -> (0 ownerChild : Not (owner = chosen)) ->
  (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value} owner (registry old) = Just row) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (LAdvance owner) old = Just (LFinishTag, oldAfter)) ->
  (0 plan : FinishPlan ne ke owner (worldState old) (registry old) row oldAfter) ->
  (0 absent : lookupFiber @{ne} {name} {key} {world} {error} {value} root (registry old) = Nothing) ->
  (0 frame : ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) old current) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  Subset (SystemState name key value world error) (\next =>
    (checkedApplyAction @{ne} @{ke} (LAdvance owner) current = Just (LFinishTag, next),
     ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) oldAfter next))
proveChosenFinish {name} {key} {world} {error} {value} ne ke owner chosen root moving child old oldAfter current _ notOwner _ ownerChild found actual
    (EmptyFinishPlan {comp} {parent} {flag} {table} {acc} view matched wrote) absent frame valid =
  Element next (positive, ownerWriteUnderNativeChildRoot ne {root} {chosen} {owner} notOwner ownerChild
    finished (worldState old) old current oldAfter next frame
    (trans (cong runtimeSnapshot wrote) (nativeReplaceSnapshot ne owner finished (worldState old) (registry old)))
    (trans (nativeReplaceSnapshot ne owner finished (worldState current) (registry current))
      (cong (\ambient => MkRuntimeSnapshot ambient (replaceEntries @{ne} owner finished (bindings (registry current))))
        (cong snapshotWorld (reachedChildHead frame)))))
  where
    0 oldOwner : Fiber name key value world error
    oldOwner = MkFiber comp parent flag table (Reloading [] acc view)

    0 finished : Fiber name key value world error
    finished = MkFiber comp parent flag table (Active acc view)

    0 next : SystemState name key value world error
    next = MkSystemState (worldState current) (replaceBinding @{ne} owner finished (registry current))

    0 currentFound : lookupFiber @{ne} owner (registry current) = Just oldOwner
    currentFound = trans (lookupUnderNativeChildRoot ne owner root chosen (\same => notOwner (sym same)) old current frame) found

    0 matchNow : targetMatches @{ne} (targetFiber @{ne} @{ke} oldOwner (registry current)) view = True
    matchNow = trans (cong (\target => targetMatches @{ne} target view)
      (targetUnderNativeChildRoot ne ke {root} {chosen} {parentName = owner} {comp = moving} {child} old current oldOwner frame)) matched

    0 positive : checkedApplyAction @{ne} @{ke} (LAdvance owner) current = Just (LFinishTag, next)
    positive = checkedFromRaw ne ke (LAdvance owner) current next LFinishTag valid
      (nativeEmptyFinishRawAtFound ne ke owner current oldOwner acc view currentFound Refl matchNow)
proveChosenFinish {name} {key} {world} {error} {value} ne ke owner chosen root moving child old oldAfter current _ notOwner notChild ownerChild found actual
    (EffectFinishPlan {comp} {parent} {flag} {table} {acc} step view capability result undo resolved ran matched wrote) absent frame valid =
  Element next (positive, ownerWriteUnderNativeChildRoot ne {root} {chosen} {owner} notOwner ownerChild
    finished (localWorld result) old current oldAfter next frame
    (trans (cong runtimeSnapshot wrote) (nativeReplaceSnapshot ne owner finished (localWorld result) (registry old)))
    (nativeReplaceSnapshot ne owner finished (localWorld result) (registry current)))
  where
    0 oldOwner : Fiber name key value world error
    oldOwner = MkFiber comp parent flag table (Reloading [step] acc view)

    0 finished : Fiber name key value world error
    finished = MkFiber comp parent flag (localTable result)
      (Active (pushLocalUndo @{ke} (componentProvisions comp) acc undo) view)

    0 next : SystemState name key value world error
    next = MkSystemState (localWorld result) (replaceBinding @{ne} owner finished (registry current))

    0 currentFound : lookupFiber @{ne} owner (registry current) = Just oldOwner
    currentFound = trans (lookupUnderNativeChildRoot ne owner root chosen (\same => notOwner (sym same)) old current frame) found

    0 resolvedNow : resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value}
      (dependencies (componentDependencies comp)) view (registry current) = Just capability
    resolvedNow = trans (committedUnderNativeChildRoot ne ke root chosen notChild old current absent frame
      (dependencies (componentDependencies comp)) view) resolved

    0 sameInput : MkLocalState (worldState current) (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table)) =
      MkLocalState (worldState old) (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table))
    sameInput = cong (\ambient => MkLocalState ambient (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table)))
      (cong snapshotWorld (reachedChildHead frame))

    0 ranNow : runStepEffect step capability (MkLocalState (worldState current)
      (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table))) = Right (result, undo)
    ranNow = trans (cong (runStepEffect step capability) sameInput) ran

    0 matchNow : targetMatches @{ne} (targetFiber @{ne} @{ke} oldOwner (registry current)) view = True
    matchNow = trans (cong (\target => targetMatches @{ne} target view)
      (targetUnderNativeChildRoot ne ke {root} {chosen} {parentName = owner} {comp = moving} {child} old current oldOwner frame)) matched

    0 raw : applyAction @{ne} @{ke} (LAdvance owner) current = Just (LFinishTag, next)
    raw = rewrite currentFound in rewrite resolvedNow in rewrite ranNow in rewrite matchNow in Refl

    0 positive : checkedApplyAction @{ne} @{ke} (LAdvance owner) current = Just (LFinishTag, next)
    positive = checkedFromRaw ne ke (LAdvance owner) current next LFinishTag valid raw
