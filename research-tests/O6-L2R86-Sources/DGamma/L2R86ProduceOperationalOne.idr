module DGamma.L2R86ProduceOperationalOne

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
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
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75ReadMixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75MixedPacketRead
import DGamma.L2R76RootInsertSnapshot
import DGamma.L2R79OneCutResidual
import DGamma.L2R79OneCutRequests
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R86OriginalOneFresh
import DGamma.L2R86OneProvisionGuard
import DGamma.L2R86RunGuardedRoot
import DGamma.L2R86RootOverlay
import DGamma.L2R86RunOverlayBegin
import DGamma.L2R86RunOverlayFinish
import DGamma.L2R86RunRetireRemove
import DGamma.L2R86CompleteMixedPacket

%default total
%unbound_implicits off

||| Produce k=1 with the actual Begin/Finish prefix retained on the
||| returned tape. The native Finish producer is called on the very opened
||| state returned by Begin, with its own ordered frame and validity.
export
produceOperationalOne :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (0 admitted : AnchoredPacketMacro actual) ->
  (one : MixedPacketRead actual FZ ** RetainedBeginFinish (mixedCoreRest one))
produceOperationalOne actual admitted = atCut (readMixedPacketCut actual FZ)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    moved : Nat
    moved = passageRoot (reachedPassage actual)

    component : Component Bool (\_ => Unit) Unit String
    component = passageComponent (reachedPassage actual)

    atCut : (cut : MixedPacketCut actual FZ) -> (one : MixedPacketRead actual FZ ** RetainedBeginFinish (mixedCoreRest one))
    atCut cut = case runGuardedRoot (fst fixtureDictionaries) (snd fixtureDictionaries) moved component
      (segmentState cut) absent allowed valid of
      Element inserted rootCheck => case runOverlayBegin actual inserted
        (trans (rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) moved component (segmentState cut) inserted OInsertTag rootCheck)
          (cong (rootOverlay moved component . runtimeSnapshot) cutExact))
        (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert moved Root component)
          (segmentState cut) inserted OInsertTag rootCheck) of
        MkCheckedSnapshotStep opened beginCheck openedOverlay => case runOverlayFinish actual opened openedOverlay
          (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) inserted opened LBeginTag beginCheck) of
          MkCheckedSnapshotStep finished finishCheck finishedOverlay => case runRetireRemove actual finished finishedOverlay
            (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) opened finished LFinishTag finishCheck) of
            Element (MkCheckedReplay final tape trail literal) entrance =>
              assemble inserted opened finished rootCheck beginCheck finishCheck final tape trail literal (fst entrance) (snd entrance)
      where
        0 cutExact : segmentState cut = oldFamily actual 1
        cutExact = mkDPairInjectiveFst (oneCutResidual actual cut)

        0 absent : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
          {value = \_ => Unit} moved (registry (segmentState cut)) = Nothing
        absent = replace {p = \state => lookupFiber @{fst fixtureDictionaries} moved (registry state) = Nothing}
          (sym cutExact) (originalOneFresh (oldFamily actual) (newFamily actual) (reachedPassage actual))

        0 allowed : provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
          {value = \_ => Unit} (componentProvisions component) (bindings (registry (segmentState cut))) = True
        allowed = replace {p = \state => provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit}
          {error = String} {value = \_ => Unit} (componentProvisions component) (bindings (registry state)) = True}
          (sym cutExact) (oneProvisionGuard actual (readMixedPacketCut actual (FS (FS (FS FZ)))))

        0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (segmentState cut) = True
        valid = replace {p = \state => registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} state = True}
          (sym cutExact) (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 (ChildOf 2) (smallComponent False))
            (oldFamily actual 0) (oldFamily actual 1) OInsertTag (insertEdge (passageOldPacket (reachedPassage actual))))

        assemble : (inserted, opened, finished : St) ->
          (0 rootCheck : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert moved Root component)
            (segmentState cut) = Just (OInsertTag, inserted)) ->
          (0 beginCheck : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 2) inserted = Just (LBeginTag, opened)) ->
          (0 finishCheck : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 2) opened = Just (LFinishTag, finished)) ->
          (final : St) -> (tape : Transitions finished final) ->
          (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape) ->
          (0 literal : nativeRequests tape = [(ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]) ->
          (0 same : runtimeSnapshot (lateRootState (restoredSquare actual)) = runtimeSnapshot final) ->
          (0 finalValid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} final = True) ->
          (one : MixedPacketRead actual FZ ** RetainedBeginFinish (mixedCoreRest one))
        assemble inserted opened finished rootCheck beginCheck finishCheck final tape trail literal same finalValid =
          (MkMixedPacketRead {actual} {slot = FZ} cut inserted absent rootCheck
            (MkCheckedReplay final (MoreTransitions beginEdge (MoreTransitions finishEdge tape))
              (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep inserted beginEdge (MoreTransitions finishEdge tape)
                (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep opened finishEdge tape trail))
              (trans (cong (\more => (LBegin 2, LBeginTag) :: (LAdvance 2, LFinishTag) :: more) literal) (sym (oneCutRequests actual cut))))
            (completeMixedPacket actual final same finalValid) ** MkRetainedBeginFinish opened finished beginCheck finishCheck tape Refl)
          where
            beginEdge : Transition inserted opened
            beginEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) LBeginTag beginCheck

            finishEdge : Transition opened finished
            finishEdge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag finishCheck
