module DGamma.L2R75NewLocatedCore

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R8CoreContract
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPassage

%default total
%unbound_implicits off

||| The new located core is immediately after the native early Root, with
||| the exact restored suffix. The extra edge belongs to its prefix only.
public export
0 newLocatedCore :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  LocatedExtendedCore Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) 2
    (restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual))
newLocatedCore (MkRestoredPassage oldStates newStates passage _ _ _ _) =
  MkLocatedExtendedCore (newStates 0) (newStates 5)
    (appendTransitions (passagePrefix passage) (MoreTransitions early NoTransitions))
    (assembledTrace (assembleCoreNative newStates (passageNewPacket passage))) (passageNewSuffix passage)
    (appendAvailability (passagePrefixTrail passage)
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (oldStates 0) early NoTransitions
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd (newStates 0))))
    (assembledTrail (assembleCoreNative newStates (passageNewPacket passage))) (passageNewSuffixTrail passage)
    (assembledActorOnly (assembleCoreNative newStates (passageNewPacket passage))) Refl
  where
    0 early : Transition (oldStates 0) (newStates 0)
    early = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert (passageRoot passage) Root (passageComponent passage))
      OInsertTag (passageEarlyRoot passage)
