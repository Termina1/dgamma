module DGamma.L2R97ProveNativeFinishAt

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
import DGamma.L2R90ChildRootFrame
import DGamma.L2R97CommittedUnderNativeChildRoot
import DGamma.L2R97FinishReplayReadback
import DGamma.L2R97LookupUnderNativeChildRoot
import DGamma.L2R97NativeFinishAt
import DGamma.L2R97OwnerWriteUnderNativeChildRoot
import DGamma.L2R97TargetUnderNativeChildRoot

%default total
%unbound_implicits off

||| Both native Finish plans replay under the real ordered frame. The
||| effect case transports the original callback equation via equality of
||| its actual inputs, not via a second runtime evaluation or callback cast.
export
0 proveNativeFinishAt : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (root : Nat) ->
  (moving, child : Component Bool (\_ => Unit) Unit String) ->
  (0 old, oldAfter, current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 row : Fiber Nat Bool (\_ => Unit) Unit String) ->
  (0 notOwner : Not (root = 2)) -> (0 notChild : Not (root = 5)) ->
  (0 found : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 (registry old) = Just row) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (LAdvance 2) old = Just (LFinishTag, oldAfter)) ->
  (0 plan : FinishPlan ne ke 2 (worldState old) (registry old) row oldAfter) ->
  (0 absent : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} root (registry old) = Nothing) ->
  (0 frame : ChildRootFrame root moving (freshFiber child (ChildOf 2)) old current) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  Subset (SystemState Nat Bool (\_ => Unit) Unit String) (\next => NativeFinishAt ne ke root moving child old oldAfter current next row)
proveNativeFinishAt ne ke root moving child old oldAfter current _ notOwner _ found actual
    (EmptyFinishPlan {comp} {parent} {flag} {table} {acc} view matched wrote) absent frame valid =
  Element next (MkNativeFinishAt actual found currentFound (EmptyFinishPlan view matched wrote) (matchNow, Refl) positive
    (ownerWriteUnderNativeChildRoot ne notOwner finished (worldState old) old current oldAfter next frame
      (trans (cong runtimeSnapshot wrote) (nativeReplaceSnapshot ne 2 finished (worldState old) (registry old)))
      (trans (nativeReplaceSnapshot ne 2 finished (worldState current) (registry current))
        (cong (\ambient => MkRuntimeSnapshot ambient (replaceEntries @{ne} 2 finished (bindings (registry current))))
          (cong snapshotWorld (reachedChildHead frame)))))
    (checkedActionTargetValid ne ke (LAdvance 2) current next LFinishTag positive))
  where
    0 owner : Fiber Nat Bool (\_ => Unit) Unit String
    owner = MkFiber comp parent flag table (Reloading [] acc view)

    0 finished : Fiber Nat Bool (\_ => Unit) Unit String
    finished = MkFiber comp parent flag table (Active acc view)

    0 next : SystemState Nat Bool (\_ => Unit) Unit String
    next = MkSystemState (worldState current) (replaceBinding @{ne} 2 finished (registry current))

    0 currentFound : lookupFiber @{ne} 2 (registry current) = Just owner
    currentFound = trans (lookupUnderNativeChildRoot ne 2 root (\same => notOwner (sym same)) old current frame) found

    0 matchNow : targetMatches @{ne} (targetFiber @{ne} @{ke} owner (registry current)) view = True
    matchNow = trans (cong (\target => targetMatches @{ne} target view)
      (targetUnderNativeChildRoot ne ke old current owner frame)) matched

    0 positive : checkedApplyAction @{ne} @{ke} (LAdvance 2) current = Just (LFinishTag, next)
    positive = checkedFromRaw ne ke (LAdvance 2) current next LFinishTag valid
      (nativeEmptyFinishRawAtFound ne ke 2 current owner acc view currentFound Refl matchNow)
proveNativeFinishAt ne ke root moving child old oldAfter current _ notOwner notChild found actual
    (EffectFinishPlan {comp} {parent} {flag} {table} {acc} step view capability result undo resolved ran matched wrote) absent frame valid =
  Element next (MkNativeFinishAt actual found currentFound (EffectFinishPlan step view capability result undo resolved ran matched wrote)
    (resolvedNow, sameInput, ranNow, matchNow, Refl) positive
    (ownerWriteUnderNativeChildRoot ne notOwner finished (localWorld result) old current oldAfter next frame
      (trans (cong runtimeSnapshot wrote) (nativeReplaceSnapshot ne 2 finished (localWorld result) (registry old)))
      (nativeReplaceSnapshot ne 2 finished (localWorld result) (registry current)))
    (checkedActionTargetValid ne ke (LAdvance 2) current next LFinishTag positive))
  where
    0 owner : Fiber Nat Bool (\_ => Unit) Unit String
    owner = MkFiber comp parent flag table (Reloading [step] acc view)

    0 finished : Fiber Nat Bool (\_ => Unit) Unit String
    finished = MkFiber comp parent flag (localTable result)
      (Active (pushLocalUndo @{ke} (componentProvisions comp) acc undo) view)

    0 next : SystemState Nat Bool (\_ => Unit) Unit String
    next = MkSystemState (localWorld result) (replaceBinding @{ne} 2 finished (registry current))

    0 currentFound : lookupFiber @{ne} 2 (registry current) = Just owner
    currentFound = trans (lookupUnderNativeChildRoot ne 2 root (\same => notOwner (sym same)) old current frame) found

    0 resolvedNow : resolveCommittedValues @{ne} @{ke} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (dependencies (componentDependencies comp)) view (registry current) = Just capability
    resolvedNow = trans (committedUnderNativeChildRoot ne ke root notChild old current absent frame
      (dependencies (componentDependencies comp)) view) resolved

    0 sameInput : MkLocalState (worldState current) (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table)) =
      MkLocalState (worldState old) (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table))
    sameInput = cong (\ambient => MkLocalState ambient (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table)))
      (cong snapshotWorld (reachedChildHead frame))

    0 ranNow : runStepEffect step capability (MkLocalState (worldState current)
      (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table))) = Right (result, undo)
    ranNow = trans (cong (runStepEffect step capability) sameInput) ran

    0 matchNow : targetMatches @{ne} (targetFiber @{ne} @{ke} owner (registry current)) view = True
    matchNow = trans (cong (\target => targetMatches @{ne} target view)
      (targetUnderNativeChildRoot ne ke old current owner frame)) matched

    0 raw : applyAction @{ne} @{ke} (LAdvance 2) current = Just (LFinishTag, next)
    raw = rewrite currentFound in rewrite resolvedNow in rewrite ranNow in rewrite matchNow in Refl

    0 positive : checkedApplyAction @{ne} @{ke} (LAdvance 2) current = Just (LFinishTag, next)
    positive = checkedFromRaw ne ke (LAdvance 2) current next LFinishTag valid raw
