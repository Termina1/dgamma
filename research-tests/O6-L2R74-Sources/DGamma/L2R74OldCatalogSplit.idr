module DGamma.L2R74OldCatalogSplit

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R20RetireScans
import DGamma.L2R32PrefixCausality
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R74OldPacketTrail

%default total
%unbound_implicits off

||| The original catalog has the common physical prefix, then its actual
||| late Root (five native packet edges later), then the original remainder.
export
0 oldCatalogSplit :
  (oldStates, newStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage oldStates newStates first oldEnd newEnd) ->
  (0 square : PacketWholeEndpointTransport oldStates newStates passage) ->
  scanRootCatalog 0 (oldPacketTrail oldStates newStates passage) =
    scanRootCatalog 0 (passagePrefixTrail passage) ++
      (MkRootCatalogEntry (transitionCount (passagePrefix passage) + 5) (passageRoot passage) (passageComponent passage) ::
       scanRootCatalog (S (transitionCount (passagePrefix passage) + 5)) (oldRemainderTrail square))
oldCatalogSplit oldStates newStates {oldEnd} passage square =
  trans (catalogOnNativeAppend (fst fixtureDictionaries) (snd fixtureDictionaries) (passageComponent passage)
    (passagePrefixTrail passage) (appendAvailability core (passageOldSuffixTrail passage)) (oldPacketTrail oldStates newStates passage))
    (cong (scanRootCatalog 0 (passagePrefixTrail passage) ++) tailCatalog)
  where
    0 core : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit)
      (assembledTrace (assembleCoreNative oldStates (passageOldPacket passage)))
    core = assembledTrail (assembleCoreNative oldStates (passageOldPacket passage))

    0 splitRoot : (at : Nat) -> scanRootCatalog at (passageOldSuffixTrail passage) =
      MkRootCatalogEntry at (passageRoot passage) (passageComponent passage) :: scanRootCatalog (S at) (oldRemainderTrail square)
    splitRoot at = factor (passageOldSuffix passage) (passageOldSuffixTrail passage) (nativeSuffixSplit square)
      where
        0 edge : Transition (oldStates 5) (lateRootState square)
        edge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
          (OInsert (passageRoot passage) Root (passageComponent passage)) OInsertTag (nativeLateRoot square)

        0 factor : (suffix : Transitions (oldStates 5) oldEnd) ->
          (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) suffix) ->
          (0 exact : MoreTransitions edge (oldRemainder square) = suffix) ->
          scanRootCatalog at trail = MkRootCatalogEntry at (passageRoot passage) (passageComponent passage) :: scanRootCatalog (S at) (oldRemainderTrail square)
        factor _ trail Refl = cong (scanRootCatalog at) (trans (nativeResearchTapeExact trail)
          (sym (nativeResearchTapeExact (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (oldStates 5) edge
            (oldRemainder square) (oldRemainderTrail square)))))

    0 tailCatalog : scanRootCatalog (transitionCount (passagePrefix passage)) (appendAvailability core (passageOldSuffixTrail passage)) =
      MkRootCatalogEntry (transitionCount (passagePrefix passage) + 5) (passageRoot passage) (passageComponent passage) ::
      scanRootCatalog (S (transitionCount (passagePrefix passage) + 5)) (oldRemainderTrail square)
    tailCatalog = trans (fst (retireNativeScanAppend (fst fixtureDictionaries) (snd fixtureDictionaries)
      (passageComponent passage) (transitionCount (passagePrefix passage)) 0 core (passageOldSuffixTrail passage)))
      (trans (cong (\off => scanRootCatalog off (passageOldSuffixTrail passage))
        (plusCommutative 5 (transitionCount (passagePrefix passage))))
        (splitRoot (transitionCount (passagePrefix passage) + 5)))
