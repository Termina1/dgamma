module DGamma.L2R86ProduceOperationalThree

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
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
import DGamma.L2R77ThreeCutResidual
import DGamma.L2R77ThreeCutRequests
import DGamma.L2R86OriginalThreeFresh
import DGamma.L2R86ThreeProvisionGuard
import DGamma.L2R86RunGuardedRoot
import DGamma.L2R86RootOverlay
import DGamma.L2R86RunRetireRemove
import DGamma.L2R86CompleteMixedPacket

%default total
%unbound_implicits off

||| Produce k=3 from the original checked packet and admitted route.
||| No k=4 or k=3 successful mixed read is used to get any native guard.
export
produceOperationalThree :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (0 admitted : AnchoredPacketMacro actual) ->
  MixedPacketRead actual (FS (FS FZ))
produceOperationalThree actual admitted = atCut (readMixedPacketCut actual (FS (FS FZ)))
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    moved : Nat
    moved = passageRoot (reachedPassage actual)

    component : Component Bool (\_ => Unit) Unit String
    component = passageComponent (reachedPassage actual)

    atCut : (cut : MixedPacketCut actual (FS (FS FZ))) -> MixedPacketRead actual (FS (FS FZ))
    atCut cut = case runGuardedRoot (fst fixtureDictionaries) (snd fixtureDictionaries) moved component
      (segmentState cut) absent allowed valid of
      Element inserted checked => case runRetireRemove actual inserted
        (trans (rootInsertSnapshot (fst fixtureDictionaries) (snd fixtureDictionaries) moved component (segmentState cut) inserted OInsertTag checked)
          (cong (rootOverlay moved component . runtimeSnapshot) cutExact))
        (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert moved Root component)
          (segmentState cut) inserted OInsertTag checked) of
        Element (MkCheckedReplay final tape trail literal) entrance =>
          MkMixedPacketRead {actual} {slot = FS (FS FZ)} cut inserted absent checked
            (MkCheckedReplay final tape trail (trans literal (sym (threeCutRequests actual cut))))
            (completeMixedPacket actual final (fst entrance) (snd entrance))
      where
        0 cutExact : segmentState cut = oldFamily actual 3
        cutExact = mkDPairInjectiveFst (threeCutResidual actual cut)

        0 absent : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
          {value = \_ => Unit} moved (registry (segmentState cut)) = Nothing
        absent = replace {p = \state => lookupFiber @{fst fixtureDictionaries} moved (registry state) = Nothing}
          (sym cutExact) (originalThreeFresh (oldFamily actual) (newFamily actual) (reachedPassage actual))

        0 allowed : provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
          {value = \_ => Unit} (componentProvisions component) (bindings (registry (segmentState cut))) = True
        allowed = replace {p = \state => provisionsDisjointFrom @{snd fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit}
          {error = String} {value = \_ => Unit} (componentProvisions component) (bindings (registry state)) = True}
          (sym cutExact) (threeProvisionGuard actual (readMixedPacketCut actual (FS (FS (FS FZ)))))

        0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (segmentState cut) = True
        valid = replace {p = \state => registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} state = True}
          (sym cutExact) (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2)
            (oldFamily actual 2) (oldFamily actual 3) LFinishTag (finishEdge (passageOldPacket (reachedPassage actual))))
