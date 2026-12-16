module DGamma.L2R74NewQuietCuts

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

||| On the restored tape the same quiet region begins with the genuine
||| earlier Root, then the replayed packet and re-executed suffix.
export
0 newQuietCuts :
  (oldStates, newStates : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (passage : PacketPassage oldStates newStates first oldEnd newEnd) ->
  (0 square : PacketWholeEndpointTransport oldStates newStates passage) ->
  (seed : Component Bool (\_ => Unit) Unit String) ->
  ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed (passagePrefix passage)
    (MoreTransitions (Fired {before = oldStates 0} {afterState = newStates 0} (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert (passageRoot passage) Root (passageComponent passage)) OInsertTag (passageEarlyRoot passage))
      (appendTransitions (assembledTrace (assembleCoreNative newStates (passageNewPacket passage))) (passageNewSuffix passage)))
newQuietCuts oldStates newStates {first} {newEnd} passage square seed =
  NativeCutStep Refl (packetQuietCuts newStates (passageNewPacket passage) seed
    (appendTransitions (passagePrefix passage) (MoreTransitions early NoTransitions)) (passageNewSuffix passage) quietAfter)
  where
    early : Transition (oldStates 0) (newStates 0)
    early = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert (passageRoot passage) Root (passageComponent passage))
      OInsertTag (passageEarlyRoot passage)

    0 quietAfter : (past : Transitions first (newStates 5)) ->
      ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past (passageNewSuffix passage)
    quietAfter past = snd (frameQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed
      (appendTransitions (appendTransitions (passagePrefix passage)
        (assembledTrace (assembleCoreNative oldStates (passageOldPacket passage))))
        (MoreTransitions (Fired {before = oldStates 5} {afterState = lateRootState square} (fst fixtureDictionaries) (snd fixtureDictionaries)
          (OInsert (passageRoot passage) Root (passageComponent passage)) OInsertTag (nativeLateRoot square)) NoTransitions))
      past (suffixNativeFrames square))
