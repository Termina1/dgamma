module DGamma.L2R75ExchangeCoreSlots

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R6Iteration
import DGamma.L2R8CoreContract
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R18ReleaseInterval
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPassage
import DGamma.L2R75OldLocatedCore
import DGamma.L2R75NewLocatedCore

%default total
%unbound_implicits off

||| Same five actions, five checked edges on each side, and the precise
||| +1 displacement of the core start (as opposed to the Root's -5).
export
0 exchangeCoreSlots :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (nativeActionWord (coreTrail (newLocatedCore actual)) = nativeActionWord (coreTrail (oldLocatedCore actual)),
   transitionCount (nativeCore (oldLocatedCore actual)) = 5,
   transitionCount (nativeCore (newLocatedCore actual)) = 5,
   transitionCount (beforeCore (oldLocatedCore actual)) = transitionCount (passagePrefix (reachedPassage actual)),
   transitionCount (beforeCore (newLocatedCore actual)) = S (transitionCount (passagePrefix (reachedPassage actual))))
exchangeCoreSlots (MkRestoredPassage oldStates newStates passage _ _ _ _) =
  (fst (packetCoreWords oldStates newStates (passageOldPacket passage) (passageNewPacket passage)),
   assembledCount (assembleCoreNative oldStates (passageOldPacket passage)),
   assembledCount (assembleCoreNative newStates (passageNewPacket passage)), Refl,
   packetPrefixShift (passagePrefix passage) (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
     (OInsert (passageRoot passage) Root (passageComponent passage)) OInsertTag (passageEarlyRoot passage)))
