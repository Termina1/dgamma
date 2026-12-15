module DGamma.L2R74OldQuietCuts

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R32PhysicalCuts
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R74FrameQuietCuts
import DGamma.L2R74PacketQuietCuts

%default total
%unbound_implicits off

||| On the original tape the quiet region begins at the packet, includes
||| the checked late Root, and continues through every native suffix frame.
export
0 oldQuietCuts :
  (oldStates, newStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage oldStates newStates first oldEnd newEnd) ->
  (0 square : PacketWholeEndpointTransport oldStates newStates passage) ->
  (seed : Component Bool (\_ => Unit) Unit String) ->
  ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed (passagePrefix passage)
    (appendTransitions (assembledTrace (assembleCoreNative oldStates (passageOldPacket passage))) (passageOldSuffix passage))
oldQuietCuts oldStates newStates {first} {oldEnd} passage square seed =
  packetQuietCuts oldStates (passageOldPacket passage) seed (passagePrefix passage) (passageOldSuffix passage) quietAfter
  where
    0 late : Transition (oldStates 5) (lateRootState square)
    late = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert (passageRoot passage) Root (passageComponent passage))
      OInsertTag (nativeLateRoot square)

    0 quietAfter : (past : Transitions first (oldStates 5)) ->
      ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past (passageOldSuffix passage)
    quietAfter past = replace {p = ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past}
      (nativeSuffixSplit square) (NativeCutStep Refl (fst (frameQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed
        (appendTransitions past (MoreTransitions late NoTransitions))
        (appendTransitions (appendTransitions (passagePrefix passage)
          (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
            (OInsert (passageRoot passage) Root (passageComponent passage)) OInsertTag (passageEarlyRoot passage)) NoTransitions))
          (assembledTrace (assembleCoreNative newStates (passageNewPacket passage)))) (suffixNativeFrames square))))
