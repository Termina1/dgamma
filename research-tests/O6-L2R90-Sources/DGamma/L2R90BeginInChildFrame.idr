module DGamma.L2R90BeginInChildFrame

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedForeignLifecycleBegin
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R15OperationSnapshots
import DGamma.L2R18LifecycleShapes
import DGamma.L2R90ChildRootActorWrite
import DGamma.L2R90ChildRootFrame
import DGamma.L2R90ChildRootLookup
import DGamma.L2R90ChildRootTarget

%default total
%unbound_implicits off

||| Produce Begin's erased native witness from the original owner/plan at
||| the real Child5-then-Root frame. Preserve the two heads at the write.
export
0 beginInChildFrame : {root : Nat} -> (0 notOwner : Not (root = 2)) ->
  {comp : Component Bool (\_ => Unit) Unit String} ->
  (old, oldAfter, current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  {row : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (0 found : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} 2 (registry old) = Just row) ->
  (0 plan : ForeignBeginPlanView Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 2
    (worldState old) (registry old) row LBeginTag oldAfter) ->
  (0 frame : ChildRootFrame root comp (freshFiber (smallComponent False) (ChildOf 2)) old current) ->
  (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} current = True) ->
  Subset (SystemState Nat Bool (\_ => Unit) Unit String) (\next =>
    (checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 2) current = Just (LBeginTag, next),
     ChildRootFrame root comp (freshFiber (smallComponent False) (ChildOf 2)) oldAfter next))
beginInChildFrame {root} notOwner {comp} old oldAfter current found
    (MkForeignBeginPlanView {component} {parent} {table} view ownerShape targetRead _ reached) frame valid =
  Element next (checkedFromRaw (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) current next LBeginTag valid
    (nativeBeginRawAtFound (fst fixtureDictionaries) (snd fixtureDictionaries) 2 current owner view currentFound Refl currentTarget),
    childRootActorWrite notOwner opened (worldState old) old current oldAfter next frame
      (trans (cong runtimeSnapshot (sym reached)) (nativeReplaceSnapshot (fst fixtureDictionaries) 2 opened (worldState old) (registry old)))
      (trans (nativeReplaceSnapshot (fst fixtureDictionaries) 2 opened (worldState current) (registry current))
        (cong (\ambient => MkRuntimeSnapshot ambient (replaceEntries @{fst fixtureDictionaries} 2 opened (bindings (registry current))))
          (cong snapshotWorld (reachedChildHead frame)))))
  where
    owner : Fiber Nat Bool (\_ => Unit) Unit String
    owner = MkFiber component parent False table (Inactive Nothing)

    opened : Fiber Nat Bool (\_ => Unit) Unit String
    opened = MkFiber component parent False table (Reloading (componentProgram component) id view)

    next : SystemState Nat Bool (\_ => Unit) Unit String
    next = MkSystemState (worldState current) (replaceBinding @{fst fixtureDictionaries} 2 opened (registry current))

    0 currentFound : lookupFiber @{fst fixtureDictionaries} 2 (registry current) = Just owner
    currentFound = trans (childRootLookup 2 root (\same => notOwner (sym same)) old current frame)
      (trans found (cong Just ownerShape))

    0 currentTarget : targetFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries} owner (registry current) = Just view
    currentTarget = trans (childRootTarget old current owner frame) targetRead
