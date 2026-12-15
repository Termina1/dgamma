module DGamma.L2R74PacketSuffixCatalog

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Iteration
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R23SelectedPhase
import DGamma.L2R32PrefixCausality

%default total
%unbound_implicits off

||| Take off the actual late Root; the subsequent checked labels agree.
||| At a common offset even the full catalog entries (payloads included)
||| agree, not merely their names or their count.
export
0 packetSuffixCatalog :
  (oldStates, newStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage oldStates newStates first oldEnd newEnd) ->
  (0 square : PacketWholeEndpointTransport oldStates newStates passage) -> (offset : Nat) ->
  scanRootCatalog offset (oldRemainderTrail square) = scanRootCatalog offset (passageNewSuffixTrail passage)
packetSuffixCatalog oldStates newStates {oldEnd} passage square offset =
  trans (catalogFromNativeLabels offset (oldRemainderTrail square))
    (trans (cong (labelCatalog offset) (trans (snd (consInjective (trans (sym observed) (passageOldAfterWord passage))))
      (sym (passageNewAfterWord passage)))) (sym (catalogFromNativeLabels offset (passageNewSuffixTrail passage))))
  where
    0 edge : Transition (oldStates 5) (lateRootState square)
    edge = Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert (passageRoot passage) Root (passageComponent passage)) OInsertTag (nativeLateRoot square)

    0 observed : nativeActionWord (passageOldSuffixTrail passage) =
      OInsert (passageRoot passage) Root (passageComponent passage) :: nativeActionWord (oldRemainderTrail square)
    observed = readSplit (passageOldSuffix passage) (passageOldSuffixTrail passage) (nativeSuffixSplit square)
      where
        0 readSplit : (run : Transitions (oldStates 5) oldEnd) ->
          (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
          (0 exact : MoreTransitions edge (oldRemainder square) = run) ->
          nativeActionWord trail = OInsert (passageRoot passage) Root (passageComponent passage) :: nativeActionWord (oldRemainderTrail square)
        readSplit _ trail Refl = cong nativeActionWord (trans (nativeResearchTapeExact trail)
          (sym (nativeResearchTapeExact (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (oldStates 5) edge
            (oldRemainder square) (oldRemainderTrail square)))))
