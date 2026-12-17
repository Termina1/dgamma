module DGamma.L2R86BeginUnderOverlay

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedForeignLifecycleBegin
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R18LifecycleShapes
import DGamma.L2R86RootOverlay
import DGamma.L2R86OverlayLookup
import DGamma.L2R86ReplaceOverlay
import DGamma.L2R86TargetUnderOverlay

%default total
%unbound_implicits off

||| Produce Begin by retaining the original native owner and successful
||| target view under a foreign inactive Root, then frame the actual write.
export
0 beginUnderOverlay : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) -> (actor, root : Nat) -> (0 foreign : Not (actor = root)) ->
  (inserted : Component key value world error) ->
  (before, after, current : SystemState Nat key value world error) -> {row : Fiber Nat key value world error} ->
  (0 found : lookupFiber @{ne} {name = Nat} {key} {world} {error} {value} actor (registry before) = Just row) ->
  (0 plan : ForeignBeginPlanView Nat key world error value ne ke actor (worldState before) (registry before) row LBeginTag after) ->
  (0 overlay : runtimeSnapshot current = rootOverlay root inserted (runtimeSnapshot before)) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  CheckedSnapshotStep Nat key world error value ne ke (LBegin actor) current LBeginTag
    (rootOverlay root inserted (runtimeSnapshot after))
beginUnderOverlay {key} {world} {error} {value} ne ke actor root foreign inserted before after current found
    (MkForeignBeginPlanView {component} {parent} {table} view ownerShape targetRead _ reached) overlay valid =
  MkCheckedSnapshotStep next (checkedFromRaw ne ke (LBegin actor) current next LBeginTag valid
    (nativeBeginRawAtFound ne ke actor current owner view currentFound Refl currentTarget))
    (trans (cong (\ambient => runtimeSnapshot (MkSystemState ambient (replaceBinding @{ne} actor opened (registry current))))
      (cong snapshotWorld overlay))
      (trans (replaceOverlay ne actor root foreign inserted opened (worldState before) before current overlay)
        (cong (rootOverlay root inserted . runtimeSnapshot) reached)))
  where
    owner : Fiber Nat key value world error
    owner = MkFiber component parent False table (Inactive Nothing)

    opened : Fiber Nat key value world error
    opened = MkFiber component parent False table (Reloading (componentProgram component) id view)

    next : SystemState Nat key value world error
    next = MkSystemState (worldState current) (replaceBinding @{ne} actor opened (registry current))

    0 currentFound : lookupFiber @{ne} actor (registry current) = Just owner
    currentFound = trans (overlayLookup ne actor root foreign inserted before current overlay) (trans found (cong Just ownerShape))

    0 currentTarget : targetFiber @{ne} @{ke} owner (registry current) = Just view
    currentTarget = trans (targetUnderOverlay ne ke root inserted owner before current overlay) targetRead
