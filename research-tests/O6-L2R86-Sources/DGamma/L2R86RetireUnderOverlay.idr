module DGamma.L2R86RetireUnderOverlay

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R15NativeControlShapes
import DGamma.L2R15OperationSnapshots
import DGamma.L2R14ActionShapes
import DGamma.L2R86RootOverlay
import DGamma.L2R86OverlayLookup
import DGamma.L2R86ReplaceOverlay

%default total
%unbound_implicits off

||| Produce the native Retire at the current, independently valid state.
||| The queried old row is carried through the foreign inactive Root, and
||| only the ordered observations of the two targets are compared.
export
0 retireUnderOverlay : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) -> (actor, root : Nat) -> (0 foreign : Not (actor = root)) ->
  (comp : Component key value world error) -> (row : Fiber Nat key value world error) ->
  (before, after, current : SystemState Nat key value world error) ->
  (0 oldFound : lookupFiber @{ne} {name = Nat} {key} {world} {error} {value} actor (registry before) = Just row) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (ORetire actor) before = Just (ORetireTag, after)) ->
  (0 overlay : runtimeSnapshot current = rootOverlay root comp (runtimeSnapshot before)) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  CheckedSnapshotStep Nat key world error value ne ke (ORetire actor) current ORetireTag
    (rootOverlay root comp (runtimeSnapshot after))
retireUnderOverlay {key} {world} {error} {value} ne ke actor root foreign comp row before after current oldFound checked overlay valid =
  MkCheckedSnapshotStep next (checkedFromRaw ne ke (ORetire actor) current next ORetireTag valid raw)
    (trans (cong (\ambient => runtimeSnapshot (MkSystemState ambient (replaceBinding @{ne} actor (retireFiber row) (registry current))))
      (cong snapshotWorld overlay))
      (trans (replaceOverlay ne actor root foreign comp (retireFiber row) (worldState before) before current overlay)
        (cong (rootOverlay root comp) (sym original))))
  where
    next : SystemState Nat key value world error
    next = MkSystemState (worldState current) (replaceBinding @{ne} actor (retireFiber row) (registry current))

    0 raw : applyAction @{ne} @{ke} (ORetire actor) current = Just (ORetireTag, next)
    raw = rewrite trans (overlayLookup ne actor root foreign comp before current overlay) oldFound in Refl

    0 original : runtimeSnapshot after = runtimeSnapshot
      (MkSystemState (worldState before) (replaceBinding @{ne} actor (retireFiber row) (registry before)))
    original = trans (nativeActionShapeSnapshot after checked (nativeRetireShape ne ke actor row before after ORetireTag oldFound checked))
      (sym (nativeReplaceSnapshot ne actor (retireFiber row) (worldState before) (registry before)))
