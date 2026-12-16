module DGamma.L2R85BuildFourCoreReplay

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72CheckedAt
import DGamma.L2R72EvaluateExpected
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R76FourCutRequests
import DGamma.L2R85FourCutCheckedRemove
import DGamma.L2R85FourCutRemoveSnapshot

%default total
%unbound_implicits off

||| Run the sole Remove at the reached Root state, then construct the
||| CheckedReplay synchronously from its actual returned native edge. Keep
||| the exact old requests and the well-formed ordered suffix entrance.
export
buildFourCoreReplay :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (cut : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  (inserted : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 rootCheck : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
      (segmentState cut) = Just (OInsertTag, inserted)) ->
  Subset (CheckedReplay inserted (nativeRequests (segmentRight cut))) (\core =>
    (runtimeSnapshot (lateRootState (restoredSquare actual)) = runtimeSnapshot (replayedEnd core),
     registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (replayedEnd core) = True))
buildFourCoreReplay actual cut inserted rootCheck =
  case evaluateExpected (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) inserted ORemoveTag of
    Left (Left refused) => void (absurd (trans (sym positive.snd) refused))
    Left (Right (seen ** mismatch)) => void (mismatch (cong fst (injective (trans (sym (resultEquation seen)) positive.snd))))
    Right (removed ** checkedRemove) => assemble removed checkedRemove
  where
    0 positive : (next : SystemState Nat Bool (\_ => Unit) Unit String **
      checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 5) inserted = Just (ORemoveTag, next))
    positive = fourCutCheckedRemove actual cut inserted rootCheck

    assemble : (removed : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 checkedRemove : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
        (ORemove 5) inserted = Just (ORemoveTag, removed)) ->
      Subset (CheckedReplay inserted (nativeRequests (segmentRight cut))) (\core =>
        (runtimeSnapshot (lateRootState (restoredSquare actual)) = runtimeSnapshot (replayedEnd core),
         registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (replayedEnd core) = True))
    assemble removed checkedRemove = Element
      (MkCheckedReplay removed (MoreTransitions edge NoTransitions)
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep inserted edge NoTransitions
          (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd removed)) (sym (fourCutRequests actual cut)))
      (fourCutRemoveSnapshot actual cut inserted removed rootCheck edge Refl,
       checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) inserted removed ORemoveTag checkedRemove)
      where
        edge : Transition inserted removed
        edge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) ORemoveTag checkedRemove
