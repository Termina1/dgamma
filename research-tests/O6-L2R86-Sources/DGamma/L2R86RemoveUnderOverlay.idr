module DGamma.L2R86RemoveUnderOverlay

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
import DGamma.L2R2SmallStates
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R10OrdinalData
import DGamma.L2R14LocalOperations
import DGamma.L2R15OperationSnapshots
import DGamma.L2R76NativeChildRemoveSnapshot
import DGamma.L2R85CheckedRemoveNoChildren
import DGamma.L2R86RootOverlay
import DGamma.L2R86OverlayLookup

%default total
%unbound_implicits off

||| Produce Child5 Remove at the reached Retire target. Transport the
||| original checked no-children guard through the ordered snapshot; the
||| added inactive Root has no parent and the original retired row survives.
export
0 removeUnderOverlay : (root : Nat) -> (0 foreign : Not (5 = root)) ->
  (comp : Component Bool (\_ => Unit) Unit String) ->
  (before, after, current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 oldFound : lookupFiber @{fst fixtureDictionaries} 5 (registry before) =
    Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))) ->
  (0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 5) before = Just (ORemoveTag, after)) ->
  (0 overlay : runtimeSnapshot current = rootOverlay root comp (runtimeSnapshot before)) ->
  (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} current = True) ->
  CheckedSnapshotStep Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (ORemove 5) current ORemoveTag (rootOverlay root comp (runtimeSnapshot after))
removeUnderOverlay root foreign comp before after current oldFound checked overlay valid =
  MkCheckedSnapshotStep next (checkedFromRaw (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5)
    current next ORemoveTag valid raw)
    (trans (nativeDeleteSnapshot (fst fixtureDictionaries) 5 (worldState current) (registry current))
      (trans (cong erase overlay) (trans commute (cong (rootOverlay root comp) (sym original)))))
  where
    next : SystemState Nat Bool (\_ => Unit) Unit String
    next = MkSystemState (worldState current) (deleteBinding @{fst fixtureDictionaries} 5 (registry current))

    erase : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
    erase (MkRuntimeSnapshot ambient entries) = MkRuntimeSnapshot ambient (deleteEntries @{fst fixtureDictionaries} 5 entries)

    0 commute : erase (rootOverlay root comp (runtimeSnapshot before)) = rootOverlay root comp (erase (runtimeSnapshot before))
    commute = cong (MkRuntimeSnapshot (worldState before))
      (localDeleteFreshHead (fst fixtureDictionaries) 5 root (freshFiber comp Root) (bindings (registry before))
        foreign (decEq @{fst fixtureDictionaries} 5 root) Refl)

    0 original : runtimeSnapshot after = erase (runtimeSnapshot before)
    original = nativeChildRemoveSnapshot (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) ORemoveTag checked) Refl

    0 noChild : hasChild @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} 5 (registry current) = False
    noChild = trans (cong (hasChildIn @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} 5) (cong snapshotBindings overlay))
        (checkedRemoveNoChildren (fst fixtureDictionaries) (snd fixtureDictionaries) 5 before after checked)

    0 raw : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 5) current = Just (ORemoveTag, next)
    raw = rewrite trans (overlayLookup (fst fixtureDictionaries) 5 root foreign comp before current overlay) oldFound in
      rewrite noChild in Refl
