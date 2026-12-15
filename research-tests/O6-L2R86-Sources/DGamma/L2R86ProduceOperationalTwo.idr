module DGamma.L2R86ProduceOperationalTwo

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
import DGamma.L2R78TwoCutResidual
import DGamma.L2R78TwoCutRequests
import DGamma.L2R78RetainedFinish
import DGamma.L2R86OriginalTwoFresh
import DGamma.L2R86TwoProvisionGuard
import DGamma.L2R86RunGuardedRoot
import DGamma.L2R86RootOverlay
import DGamma.L2R86RunOverlayFinish
import DGamma.L2R86RunRetireRemove
import DGamma.L2R86CompleteMixedPacket

%default total
%unbound_implicits off

||| Produce k=2, with a successful Finish on precisely the core returned.
||| The synchronous prepend keeps the actual native tail's final state
||| available for C05; no second lifecycle evaluation and no k=3 success
||| is read at the new post-Finish state.
export
produceOperationalTwo :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (0 admitted : AnchoredPacketMacro actual) ->
  (two : MixedPacketRead actual (FS FZ) ** RetainedFinish (mixedCoreRest two))
produceOperationalTwo actual admitted = atCut (readMixedPacketCut actual (FS FZ))
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    moved : Nat
    moved = passageRoot (reachedPassage actual)

    component : Component Bool (\_ => Unit) Unit String
    component = passageComponent (reachedPassage actual)

    atCut : (cut : MixedPacketCut actual (FS FZ)) -> (two : MixedPacketRead actual (FS FZ) ** RetainedFinish (mixedCoreRest two))
    atCut cut = case runGuardedRoot (fst fixtureDictionaries) (snd fixtureDictionaries) moved component
      (segmentState cut) absent allowed valid of
      Element inserted rootCheck => case runOverlayFinish actual inserted
        (trans (rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) moved component (segmentState cut) inserted OInsertTag rootCheck)
          (cong (rootOverlay moved component . runtimeSnapshot) cutExact))
        (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert moved Root component)
          (segmentState cut) inserted OInsertTag rootCheck) of
        MkCheckedSnapshotStep finished finishCheck finishedOverlay => case runRetireRemove actual finished finishedOverlay
          (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) inserted finished LFinishTag finishCheck) of
          Element (MkCheckedReplay final tape trail literal) entrance =>
            assemble inserted finished rootCheck finishCheck final tape trail literal (fst entrance) (snd entrance)
      where
        0 cutExact : segmentState cut = oldFamily actual 2
        cutExact = mkDPairInjectiveFst (twoCutResidual actual cut)

        0 absent : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
          {value = \_ => Unit} moved (registry (segmentState cut)) = Nothing
        absent = replace {p = \state => lookupFiber @{fst fixtureDictionaries} moved (registry state) = Nothing}
          (sym cutExact) (originalTwoFresh (oldFamily actual) (newFamily actual) (reachedPassage actual))

        0 allowed : provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
          {value = \_ => Unit} (componentProvisions component) (bindings (registry (segmentState cut))) = True
        allowed = replace {p = \state => provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit}
          {error = String} {value = \_ => Unit} (componentProvisions component) (bindings (registry state)) = True}
          (sym cutExact) (twoProvisionGuard actual (readMixedPacketCut actual (FS (FS (FS FZ)))))

        0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (segmentState cut) = True
        valid = replace {p = \state => registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} state = True}
          (sym cutExact) (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2)
            (oldFamily actual 1) (oldFamily actual 2) LBeginTag (beginEdge (passageOldPacket (reachedPassage actual))))

        assemble : (inserted, finished : St) ->
          (0 rootCheck : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert moved Root component)
            (segmentState cut) = Just (OInsertTag, inserted)) ->
          (0 finishCheck : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 2) inserted = Just (LFinishTag, finished)) ->
          (final : St) -> (tape : Transitions finished final) ->
          (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape) ->
          (0 literal : nativeRequests tape = [(ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]) ->
          (0 same : runtimeSnapshot (lateRootState (restoredSquare actual)) = runtimeSnapshot final) ->
          (0 finalValid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} final = True) ->
          (two : MixedPacketRead actual (FS FZ) ** RetainedFinish (mixedCoreRest two))
        assemble inserted finished rootCheck finishCheck final tape trail literal same finalValid =
          (MkMixedPacketRead {actual} {slot = FS FZ} cut inserted absent rootCheck
            (MkCheckedReplay final (MoreTransitions edge tape)
              (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep inserted edge tape trail)
              (trans (cong ((LAdvance 2, LFinishTag) ::) literal) (sym (twoCutRequests actual cut))))
            (completeMixedPacket actual final same finalValid) ** MkRetainedFinish finished finishCheck tape Refl)
          where
            edge : Transition inserted finished
            edge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag finishCheck
