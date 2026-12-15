module DGamma.L2R75NewPacketRoot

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
import DGamma.L2R75NewSegmentSplit

%default total
%unbound_implicits off

||| The early checked Root uses the unchanged prefix and the exact native
||| restored continuation. Its prefix is definitionally the shared prefix.
public export
0 newPacketRoot :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  LocatedActionOccurrence (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
    (restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual))
newPacketRoot actual@(MkRestoredPassage oldStates newStates passage _ _ _ _) =
  MkLocatedActionOccurrence (oldStates 0) (newStates 0) (passagePrefix passage)
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert (passageRoot passage) Root (passageComponent passage))
      OInsertTag (passageEarlyRoot passage))
    (appendTransitions (assembledTrace (assembleCoreNative newStates (passageNewPacket passage))) (passageNewSuffix passage))
    Refl (newSegmentSplit actual)
