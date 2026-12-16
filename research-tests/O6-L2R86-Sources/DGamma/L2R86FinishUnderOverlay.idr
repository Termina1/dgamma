module DGamma.L2R86FinishUnderOverlay

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R18LifecycleShapes
import DGamma.L2R71FinishPlan
import DGamma.L2R86RootOverlay
import DGamma.L2R86OverlayLookup
import DGamma.L2R86ReplaceOverlay
import DGamma.L2R86TargetUnderOverlay
import DGamma.L2R86CommittedUnderOverlay

%default total
%unbound_implicits off

||| Produce a checked Finish from one original plan. In the terminal
||| callback case the installed owner, committed capability, local world
||| and restricted owner table select exactly the original result and undo.
export
0 finishUnderOverlay : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) -> (actor, root : Nat) -> (0 foreign : Not (actor = root)) ->
  (inserted : Component key value world error) ->
  (before, after, current : SystemState Nat key value world error) ->
  {row : Fiber Nat key value world error} ->
  (0 found : lookupFiber @{ne} {name = Nat} {key} {world} {error} {value} actor (registry before) = Just row) ->
  (0 plan : FinishPlan ne ke actor (worldState before) (registry before) row after) ->
  (0 absent : lookupFiber @{ne} {name = Nat} {key} {world} {error} {value} root (registry before) = Nothing) ->
  (0 overlay : runtimeSnapshot current = rootOverlay root inserted (runtimeSnapshot before)) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  CheckedSnapshotStep Nat key world error value ne ke (LAdvance actor) current LFinishTag
    (rootOverlay root inserted (runtimeSnapshot after))
finishUnderOverlay {key} {world} {error} {value} ne ke actor root foreign inserted before after current found
    (EmptyFinishPlan {comp} {parent} {flag} {table} {acc} view matched reached) absent overlay valid =
  MkCheckedSnapshotStep next (checkedFromRaw ne ke (LAdvance actor) current next LFinishTag valid
    (nativeEmptyFinishRawAtFound ne ke actor current owner acc view currentFound Refl currentMatched))
    (trans (cong (\ambient => runtimeSnapshot (MkSystemState ambient (replaceBinding @{ne} actor finished (registry current))))
      (cong snapshotWorld overlay))
      (trans (replaceOverlay ne actor root foreign inserted finished (worldState before) before current overlay)
        (cong (rootOverlay root inserted . runtimeSnapshot) (sym reached))))
  where
    owner : Fiber Nat key value world error
    owner = MkFiber comp parent flag table (Reloading [] acc view)

    finished : Fiber Nat key value world error
    finished = MkFiber comp parent flag table (Active acc view)

    next : SystemState Nat key value world error
    next = MkSystemState (worldState current) (replaceBinding @{ne} actor finished (registry current))

    0 currentFound : lookupFiber @{ne} actor (registry current) = Just owner
    currentFound = trans (overlayLookup ne actor root foreign inserted before current overlay) found

    0 currentMatched : targetMatches @{ne} (targetFiber @{ne} @{ke} owner (registry current)) view = True
    currentMatched = trans (cong (\target => targetMatches @{ne} target view)
      (targetUnderOverlay ne ke root inserted owner before current overlay)) matched
finishUnderOverlay {key} {world} {error} {value} ne ke actor root foreign inserted before after current found
    (EffectFinishPlan {comp} {parent} {flag} {table} {acc} step view capability result undo resolved ran matched reached) absent overlay valid =
  MkCheckedSnapshotStep next (checkedFromRaw ne ke (LAdvance actor) current next LFinishTag valid raw)
    (trans (replaceOverlay ne actor root foreign inserted finished (localWorld result) before current overlay)
      (cong (rootOverlay root inserted . runtimeSnapshot) (sym reached)))
  where
    owner : Fiber Nat key value world error
    owner = MkFiber comp parent flag table (Reloading [step] acc view)

    finished : Fiber Nat key value world error
    finished = MkFiber comp parent flag (localTable result) (Active (pushLocalUndo @{ke} (componentProvisions comp) acc undo) view)

    next : SystemState Nat key value world error
    next = MkSystemState (localWorld result) (replaceBinding @{ne} actor finished (registry current))

    0 currentFound : lookupFiber @{ne} actor (registry current) = Just owner
    currentFound = trans (overlayLookup ne actor root foreign inserted before current overlay) found

    0 currentResolved : resolveCommittedValues @{ne} @{ke} {name = Nat} {key} {world} {error} {value}
      (dependencies (componentDependencies comp)) view (registry current) = Just capability
    currentResolved = trans (committedUnderOverlay ne ke root inserted before current absent overlay
      (dependencies (componentDependencies comp)) view) resolved

    0 currentRan : runStepEffect step capability (MkLocalState (worldState current)
      (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table))) = Right (result, undo)
    currentRan = trans (cong (\ambient => runStepEffect step capability (MkLocalState ambient
      (restrictOwnedPreservingOrder @{ke} (componentProvisions comp) (ownedValues table)))) (cong snapshotWorld overlay)) ran

    0 currentMatched : targetMatches @{ne} (targetFiber @{ne} @{ke} owner (registry current)) view = True
    currentMatched = trans (cong (\target => targetMatches @{ne} target view)
      (targetUnderOverlay ne ke root inserted owner before current overlay)) matched

    0 raw : applyAction @{ne} @{ke} (LAdvance actor) current = Just (LFinishTag, next)
    raw = rewrite currentFound in rewrite currentResolved in rewrite currentRan in rewrite currentMatched in Refl
