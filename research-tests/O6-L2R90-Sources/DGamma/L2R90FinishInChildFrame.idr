module DGamma.L2R90FinishInChildFrame

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R15OperationSnapshots
import DGamma.L2R18LifecycleShapes
import DGamma.L2R71FinishPlan
import DGamma.L2R90ChildRootActorWrite
import DGamma.L2R90ChildRootCommitted
import DGamma.L2R90ChildRootFrame
import DGamma.L2R90ChildRootLookup
import DGamma.L2R90ChildRootTarget

%default total
%unbound_implicits off

||| Produce Finish's erased native witness under the real ordered frame.
||| The effect case uses the original committed values, local input, result
||| and undo; it does not run an additional callback at runtime.
export
0 finishInChildFrame : {root : Nat} -> (0 notOwner : Not (root = 2)) -> (0 notChild : Not (root = 5)) ->
  {comp : Component Bool (\_ => Unit) Unit String} ->
  (old, oldAfter, current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  {row : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (0 found : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} 2 (registry old) = Just row) ->
  (0 plan : FinishPlan (fst fixtureDictionaries) (snd fixtureDictionaries) 2 (worldState old) (registry old) row oldAfter) ->
  (0 absent : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit}
    {error = String} {value = \_ => Unit} root (registry old) = Nothing) ->
  (0 frame : ChildRootFrame root comp (freshFiber (smallComponent False) (ChildOf 2)) old current) ->
  (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} current = True) ->
  Subset (SystemState Nat Bool (\_ => Unit) Unit String) (\next =>
    (checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 2) current = Just (LFinishTag, next),
     ChildRootFrame root comp (freshFiber (smallComponent False) (ChildOf 2)) oldAfter next))
finishInChildFrame {root} notOwner notChild old oldAfter current found
    (EmptyFinishPlan {comp} {parent} {flag} {table} {acc} view matched reached) absent frame valid =
  Element next (checkedFromRaw (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) current next LFinishTag valid
    (nativeEmptyFinishRawAtFound (fst fixtureDictionaries) (snd fixtureDictionaries) 2 current owner acc view currentFound Refl currentMatched),
    childRootActorWrite notOwner finished (worldState old) old current oldAfter next frame
      (trans (cong runtimeSnapshot reached) (nativeReplaceSnapshot (fst fixtureDictionaries) 2 finished (worldState old) (registry old)))
      (trans (nativeReplaceSnapshot (fst fixtureDictionaries) 2 finished (worldState current) (registry current))
        (cong (\ambient => MkRuntimeSnapshot ambient (replaceEntries @{fst fixtureDictionaries} 2 finished (bindings (registry current))))
          (cong snapshotWorld (reachedChildHead frame)))))
  where
    owner : Fiber Nat Bool (\_ => Unit) Unit String
    owner = MkFiber comp parent flag table (Reloading [] acc view)

    finished : Fiber Nat Bool (\_ => Unit) Unit String
    finished = MkFiber comp parent flag table (Active acc view)

    next : SystemState Nat Bool (\_ => Unit) Unit String
    next = MkSystemState (worldState current) (replaceBinding @{fst fixtureDictionaries} 2 finished (registry current))

    0 currentFound : lookupFiber @{fst fixtureDictionaries} 2 (registry current) = Just owner
    currentFound = trans (childRootLookup 2 root (\same => notOwner (sym same)) old current frame) found

    0 currentMatched : targetMatches @{fst fixtureDictionaries} (targetFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      owner (registry current)) view = True
    currentMatched = trans (cong (\target => targetMatches @{fst fixtureDictionaries} target view)
      (childRootTarget old current owner frame)) matched
finishInChildFrame {root} notOwner notChild old oldAfter current found
    (EffectFinishPlan {comp} {parent} {flag} {table} {acc} step view capability result undo resolved ran matched reached) absent frame valid =
  Element next (checkedFromRaw (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) current next LFinishTag valid raw,
    childRootActorWrite notOwner finished (localWorld result) old current oldAfter next frame
      (trans (cong runtimeSnapshot reached) (nativeReplaceSnapshot (fst fixtureDictionaries) 2 finished (localWorld result) (registry old)))
      (nativeReplaceSnapshot (fst fixtureDictionaries) 2 finished (localWorld result) (registry current)))
  where
    owner : Fiber Nat Bool (\_ => Unit) Unit String
    owner = MkFiber comp parent flag table (Reloading [step] acc view)

    finished : Fiber Nat Bool (\_ => Unit) Unit String
    finished = MkFiber comp parent flag (localTable result)
      (Active (pushLocalUndo @{snd fixtureDictionaries} (componentProvisions comp) acc undo) view)

    next : SystemState Nat Bool (\_ => Unit) Unit String
    next = MkSystemState (localWorld result) (replaceBinding @{fst fixtureDictionaries} 2 finished (registry current))

    0 currentFound : lookupFiber @{fst fixtureDictionaries} 2 (registry current) = Just owner
    currentFound = trans (childRootLookup 2 root (\same => notOwner (sym same)) old current frame) found

    0 currentResolved : resolveCommittedValues @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (dependencies (componentDependencies comp)) view (registry current) = Just capability
    currentResolved = trans (childRootCommitted root notChild old current absent frame
      (dependencies (componentDependencies comp)) view) resolved

    0 currentRan : runStepEffect step capability (MkLocalState (worldState current)
      (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (componentProvisions comp) (ownedValues table))) = Right (result, undo)
    currentRan = trans (cong (\ambient => runStepEffect step capability (MkLocalState ambient
      (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (componentProvisions comp) (ownedValues table))))
      (cong snapshotWorld (reachedChildHead frame))) ran

    0 currentMatched : targetMatches @{fst fixtureDictionaries} (targetFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      owner (registry current)) view = True
    currentMatched = trans (cong (\target => targetMatches @{fst fixtureDictionaries} target view)
      (childRootTarget old current owner frame)) matched

    0 raw : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 2) current = Just (LFinishTag, next)
    raw = rewrite currentFound in rewrite currentResolved in rewrite currentRan in rewrite currentMatched in Refl
