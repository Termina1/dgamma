module DGamma.L2R86RunRetireRemove

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R14LocalOperations
import DGamma.L2R15OperationSnapshots
import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateExpected
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R76NativeChildRemoveSnapshot
import DGamma.L2R76RootInsertSnapshot
import DGamma.L2R77NativeChildRetireSnapshot
import DGamma.L2R85RootDiffersFromChild
import DGamma.L2R86RootOverlay
import DGamma.L2R86OverlayLookup
import DGamma.L2R86ReplaceOverlay
import DGamma.L2R86RetireUnderOverlay
import DGamma.L2R86RemoveUnderOverlay

%default total
%unbound_implicits off

||| Native shared Retire/Remove continuation at the actual post-control
||| overlay. Evaluate each concrete request once and certify its observed
||| successor. The suffix starts at the same ordered snapshot as late Root.
export
runRetireRemove :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (current : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 overlay : runtimeSnapshot current = rootOverlay (passageRoot (reachedPassage actual))
    (passageComponent (reachedPassage actual)) (runtimeSnapshot (oldFamily actual 3))) ->
  (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} current = True) ->
  Subset (CheckedReplay current [(ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]) (\core =>
    (runtimeSnapshot (lateRootState (restoredSquare actual)) = runtimeSnapshot (replayedEnd core),
     registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (replayedEnd core) = True))
runRetireRemove actual current overlay valid = case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 5) current ORetireTag of
  Left (Left refused) => void (absurd (trans (sym (snapshotChecked canRetire)) refused))
  Left (Right (seen ** mismatch)) => void (mismatch (justInjective (cong (map fst) (trans (sym (resultEquation seen)) (snapshotChecked canRetire)))))
  Right (retired ** checked) => finish retired checked
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    packet : CoreNativePacket (oldFamily actual)
    packet = passageOldPacket (reachedPassage actual)

    moved : Nat
    moved = passageRoot (reachedPassage actual)

    component : Component Bool (\_ => Unit) Unit String
    component = passageComponent (reachedPassage actual)

    row : Fiber Nat Bool (\_ => Unit) Unit String
    row = freshFiber (smallComponent False) (ChildOf 2)

    0 distinct : Not (5 = moved)
    distinct same = rootDiffersFromChild (oldFamily actual) (newFamily actual) (reachedPassage actual) (sym same)

    0 canRetire : CheckedSnapshotStep Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (ORetire 5) current ORetireTag (rootOverlay moved component (runtimeSnapshot (oldFamily actual 4)))
    canRetire = retireUnderOverlay (fst fixtureDictionaries) (snd fixtureDictionaries) 5 moved distinct component row
      (oldFamily actual 3) (oldFamily actual 4) current (retireSource packet) (retireEdge packet) overlay valid

    finish : (retired : St) -> (0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (ORetire 5) current = Just (ORetireTag, retired)) ->
      Subset (CheckedReplay current [(ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]) (\core =>
        (runtimeSnapshot (lateRootState (restoredSquare actual)) = runtimeSnapshot (replayedEnd core),
         registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (replayedEnd core) = True))
    finish retired checked = case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) retired ORemoveTag of
      Left (Left refused) => void (absurd (trans (sym (snapshotChecked canRemove)) refused))
      Left (Right (seen ** mismatch)) => void (mismatch (justInjective (cong (map fst) (trans (sym (resultEquation seen)) (snapshotChecked canRemove)))))
      Right (removed ** removedCheck) => package removed removedCheck
      where
        retire : Transition current retired
        retire = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 5) ORetireTag checked

        0 retiredOverlay : runtimeSnapshot retired = rootOverlay moved component (runtimeSnapshot (oldFamily actual 4))
        retiredOverlay = trans (nativeChildRetireSnapshot retire Refl
          (trans (overlayLookup (fst fixtureDictionaries) 5 moved distinct component (oldFamily actual 3) current overlay) (retireSource packet)))
          (trans (sym (nativeReplaceSnapshot (fst fixtureDictionaries) 5 (retireFiber row) (worldState current) (registry current)))
            (trans (cong (\ambient => runtimeSnapshot (MkSystemState ambient (replaceBinding @{fst fixtureDictionaries} 5
              (retireFiber row) (registry current)))) (cong snapshotWorld overlay))
              (trans (replaceOverlay (fst fixtureDictionaries) 5 moved distinct component (retireFiber row)
                (worldState (oldFamily actual 3)) (oldFamily actual 3) current overlay)
                (cong (rootOverlay moved component) (trans
                  (nativeReplaceSnapshot (fst fixtureDictionaries) 5 (retireFiber row) (worldState (oldFamily actual 3)) (registry (oldFamily actual 3)))
                  (sym (nativeChildRetireSnapshot (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 5) ORetireTag
                    (retireEdge packet)) Refl (retireSource packet))))))))

        0 canRemove : CheckedSnapshotStep Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
          (ORemove 5) retired ORemoveTag (rootOverlay moved component (runtimeSnapshot (oldFamily actual 5)))
        canRemove = removeUnderOverlay moved distinct component (oldFamily actual 4) (oldFamily actual 5) retired
          (removeSource packet) (removeEdge packet) retiredOverlay
          (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 5) current retired ORetireTag checked)

        erase : RuntimeSnapshot Nat Bool Unit String (\_ => Unit) -> RuntimeSnapshot Nat Bool Unit String (\_ => Unit)
        erase (MkRuntimeSnapshot ambient entries) = MkRuntimeSnapshot ambient (deleteEntries @{fst fixtureDictionaries} 5 entries)

        package : (removed : St) -> (0 removedCheck : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
          (ORemove 5) retired = Just (ORemoveTag, removed)) ->
          Subset (CheckedReplay current [(ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]) (\core =>
            (runtimeSnapshot (lateRootState (restoredSquare actual)) = runtimeSnapshot (replayedEnd core),
             registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (replayedEnd core) = True))
        package removed removedCheck = Element
          (MkCheckedReplay removed (MoreTransitions retire (MoreTransitions remove NoTransitions))
            (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep current retire (MoreTransitions remove NoTransitions)
              (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep retired remove NoTransitions
                (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd removed))) Refl)
          (trans (rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) moved component
            (oldFamily actual 5) (lateRootState (restoredSquare actual)) OInsertTag (nativeLateRoot (restoredSquare actual))) (sym suffixOverlay),
           checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) retired removed ORemoveTag removedCheck)
          where
            remove : Transition retired removed
            remove = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) ORemoveTag removedCheck

            0 suffixOverlay : runtimeSnapshot removed = rootOverlay moved component (runtimeSnapshot (oldFamily actual 5))
            suffixOverlay = trans (nativeChildRemoveSnapshot remove Refl) (trans (cong erase retiredOverlay)
              (trans (cong (MkRuntimeSnapshot (worldState (oldFamily actual 4)))
                (localDeleteFreshHead (fst fixtureDictionaries) 5 moved (freshFiber component Root) (bindings (registry (oldFamily actual 4)))
                  distinct (decEq @{fst fixtureDictionaries} 5 moved) Refl))
                (cong (rootOverlay moved component) (sym (nativeChildRemoveSnapshot
                  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) ORemoveTag (removeEdge packet)) Refl)))))
