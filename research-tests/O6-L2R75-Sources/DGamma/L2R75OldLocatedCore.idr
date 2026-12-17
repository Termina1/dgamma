module DGamma.L2R75OldLocatedCore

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

||| This located core shares the original prefix, original core assembly,
||| and original suffix of R72. No reconstruction of a different old tape.
public export
0 oldLocatedCore :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  LocatedExtendedCore Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) 2 run
oldLocatedCore (MkRestoredPassage oldStates newStates passage originalExact _ _ _) =
  MkLocatedExtendedCore (oldStates 0) (oldStates 5) (passagePrefix passage)
    (assembledTrace (assembleCoreNative oldStates (passageOldPacket passage))) (passageOldSuffix passage)
    (passagePrefixTrail passage) (assembledTrail (assembleCoreNative oldStates (passageOldPacket passage)))
    (passageOldSuffixTrail passage) (assembledActorOnly (assembleCoreNative oldStates (passageOldPacket passage)))
    originalExact
