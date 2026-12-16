module DGamma.L2R75OldPacketRoot

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPassage
import DGamma.L2R75OldSegmentSplit

%default total
%unbound_implicits off

||| This is the late checked Root immediately after the physical old core,
||| not a name-membership witness. R72's old remainder is erased capital.
public export
0 oldPacketRoot :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  LocatedActionOccurrence (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) run
oldPacketRoot actual@(MkRestoredPassage oldStates newStates passage _ _ _ square) =
  MkLocatedActionOccurrence (oldStates 5) (lateRootState square)
    (appendTransitions (passagePrefix passage) (assembledTrace (assembleCoreNative oldStates (passageOldPacket passage))))
    late (oldRemainder square) Refl
    (trans (appendTransitionsAssociative (passagePrefix passage) (assembledTrace (assembleCoreNative oldStates (passageOldPacket passage)))
      (MoreTransitions late (oldRemainder square))) (oldSegmentSplit actual))
  where
    0 late : Transition (oldStates 5) (lateRootState square)
    late = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert (passageRoot passage) Root (passageComponent passage))
      OInsertTag (nativeLateRoot square)
