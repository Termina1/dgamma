module DGamma.L2R97ProveNativeBeginAt

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignLifecycleBegin
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4RuntimeBindings
import DGamma.L2R15OperationSnapshots
import DGamma.L2R18LifecycleShapes
import DGamma.L2R85CheckedBeginOwner
import DGamma.L2R90ChildRootFrame
import DGamma.L2R97LookupUnderNativeChildRoot
import DGamma.L2R97NativeBeginAt
import DGamma.L2R97OwnerWriteUnderNativeChildRoot
import DGamma.L2R97TargetUnderNativeChildRoot

%default total
%unbound_implicits off

||| Invert the original native Begin at its own decisions. Its chosen
||| owner, target view and opened row supply the erased proof for a checked
||| Begin at this framed source, before making the single runtime trial.
export
0 proveNativeBeginAt : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (root : Nat) ->
  (moving, child : Component Bool (\_ => Unit) Unit String) ->
  (0 old, oldAfter, current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 notOwner : Not (root = 2)) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (LBegin 2) old = Just (LBeginTag, oldAfter)) ->
  (0 frame : ChildRootFrame root moving (freshFiber child (ChildOf 2)) old current) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  Subset (SystemState Nat Bool (\_ => Unit) Unit String) (NativeBeginAt ne ke root moving child old oldAfter current)
proveNativeBeginAt ne ke root moving child (MkSystemState ambient cells) oldAfter current notOwner actual frame valid =
  case checkedBeginOwner ne ke 2 (MkSystemState ambient cells) oldAfter actual of
    (owner ** found) => replay owner found (foreignBeginPlanView ne ke 2 ambient cells owner found LBeginTag oldAfter
      (checkedActionProjects ne ke (LBegin 2) (MkSystemState ambient cells) oldAfter LBeginTag actual))
  where
    0 replay : (owner : Fiber Nat Bool (\_ => Unit) Unit String) ->
      (0 found : lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 2 cells = Just owner) ->
      (0 plan : ForeignBeginPlanView Nat Bool Unit String (\_ => Unit) ne ke 2 ambient cells owner LBeginTag oldAfter) ->
      Subset (SystemState Nat Bool (\_ => Unit) Unit String)
        (NativeBeginAt ne ke root moving child (MkSystemState ambient cells) oldAfter current)
    replay owner found (MkForeignBeginPlanView {component} {parent} {table} view ownerShape targetRead tagRead wrote) =
      Element next (MkNativeBeginAt actual owner found (MkForeignBeginPlanView view ownerShape targetRead tagRead wrote) opened
        (replace {p = \state => lookupFiber @{ne} 2 (registry state) = Just opened} wrote
          (lookupReplacedFiber @{ne} 2 original opened cells (trans found (cong Just ownerShape))))
        (lookupReplacedFiber @{ne} 2 original opened (registry current) currentFound)
        positive
        (ownerWriteUnderNativeChildRoot ne notOwner opened ambient (MkSystemState ambient cells) current oldAfter next frame
          (trans (cong runtimeSnapshot (sym wrote)) (nativeReplaceSnapshot ne 2 opened ambient cells))
          (trans (nativeReplaceSnapshot ne 2 opened (worldState current) (registry current))
            (cong (\w => MkRuntimeSnapshot w (replaceEntries @{ne} 2 opened (bindings (registry current))))
              (cong snapshotWorld (reachedChildHead frame)))))
        (checkedActionTargetValid ne ke (LBegin 2) current next LBeginTag positive))
      where
        0 original : Fiber Nat Bool (\_ => Unit) Unit String
        original = MkFiber component parent False table (Inactive Nothing)

        0 opened : Fiber Nat Bool (\_ => Unit) Unit String
        opened = MkFiber component parent False table (Reloading (componentProgram component) id view)

        0 next : SystemState Nat Bool (\_ => Unit) Unit String
        next = MkSystemState (worldState current) (replaceBinding @{ne} 2 opened (registry current))

        0 currentFound : lookupFiber @{ne} 2 (registry current) = Just original
        currentFound = trans (lookupUnderNativeChildRoot ne 2 root (\same => notOwner (sym same)) (MkSystemState ambient cells) current frame)
          (trans found (cong Just ownerShape))

        0 currentTarget : targetFiber @{ne} @{ke} original (registry current) = Just view
        currentTarget = trans (targetUnderNativeChildRoot ne ke (MkSystemState ambient cells) current original frame) targetRead

        0 positive : checkedApplyAction @{ne} @{ke} (LBegin 2) current = Just (LBeginTag, next)
        positive = checkedFromRaw ne ke (LBegin 2) current next LBeginTag valid
          (nativeBeginRawAtFound ne ke 2 current original view currentFound Refl currentTarget)
