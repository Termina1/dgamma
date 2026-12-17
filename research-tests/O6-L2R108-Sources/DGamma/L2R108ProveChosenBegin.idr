module DGamma.L2R108ProveChosenBegin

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
import DGamma.L2R108ChosenChildFrame
import DGamma.L2R108LookupUnderChosenFrame
import DGamma.L2R108TargetUnderChosenFrame
import DGamma.L2R108WriteUnderChosenFrame

%default total
%unbound_implicits off

||| Native Begin on the actual reached ordered frame. The original owner
||| and actual target view determine the replacement on both sides.
export
0 proveChosenBegin : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, chosen, root : name) ->
  (moving, child : Component key value world error) ->
  (0 old, oldAfter, current : SystemState name key value world error) ->
  (0 notOwner : Not (root = owner)) -> (0 ownerChild : Not (owner = chosen)) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (LBegin owner) old = Just (LBeginTag, oldAfter)) ->
  (0 frame : ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) old current) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  Subset (SystemState name key value world error) (\next =>
    (checkedApplyAction @{ne} @{ke} (LBegin owner) current = Just (LBeginTag, next),
     ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) oldAfter next))
proveChosenBegin {name} {key} {world} {error} {value} ne ke owner chosen root moving child
    (MkSystemState ambient cells) oldAfter current notOwner ownerChild actual frame valid =
  case checkedBeginOwner ne ke owner (MkSystemState ambient cells) oldAfter actual of
    (row ** found) => replay row found (foreignBeginPlanView ne ke owner ambient cells row found LBeginTag oldAfter
      (checkedActionProjects ne ke (LBegin owner) (MkSystemState ambient cells) oldAfter LBeginTag actual))
  where
    0 replay : (row : Fiber name key value world error) ->
      (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value} owner cells = Just row) ->
      (0 plan : ForeignBeginPlanView name key world error value ne ke owner ambient cells row LBeginTag oldAfter) ->
      Subset (SystemState name key value world error) (\next =>
        (checkedApplyAction @{ne} @{ke} (LBegin owner) current = Just (LBeginTag, next),
         ChosenChildFrame chosen root moving (freshFiber child (ChildOf owner)) oldAfter next))
    replay row found (MkForeignBeginPlanView {component} {parent} {table} view ownerShape targetRead tagRead wrote) =
      Element next (positive, ownerWriteUnderNativeChildRoot ne {root} {chosen} {owner} notOwner ownerChild opened ambient
        (MkSystemState ambient cells) current oldAfter next frame
        (trans (cong runtimeSnapshot (sym wrote)) (nativeReplaceSnapshot ne owner opened ambient cells))
        (trans (nativeReplaceSnapshot ne owner opened (worldState current) (registry current))
          (cong (\w => MkRuntimeSnapshot w (replaceEntries @{ne} owner opened (bindings (registry current))))
            (cong snapshotWorld (reachedChildHead frame)))))
      where
        0 original : Fiber name key value world error
        original = MkFiber component parent False table (Inactive Nothing)

        0 opened : Fiber name key value world error
        opened = MkFiber component parent False table (Reloading (componentProgram component) id view)

        0 next : SystemState name key value world error
        next = MkSystemState (worldState current) (replaceBinding @{ne} owner opened (registry current))

        0 currentFound : lookupFiber @{ne} owner (registry current) = Just original
        currentFound = trans (lookupUnderNativeChildRoot ne owner root chosen (\same => notOwner (sym same))
          (MkSystemState ambient cells) current frame) (trans found (cong Just ownerShape))

        0 currentTarget : targetFiber @{ne} @{ke} original (registry current) = Just view
        currentTarget = trans (targetUnderNativeChildRoot ne ke {root} {chosen} {parentName = owner}
          {comp = moving} {child} (MkSystemState ambient cells) current original frame) targetRead

        0 positive : checkedApplyAction @{ne} @{ke} (LBegin owner) current = Just (LBeginTag, next)
        positive = checkedFromRaw ne ke (LBegin owner) current next LBeginTag valid
          (nativeBeginRawAtFound ne ke owner current original view currentFound Refl currentTarget)
