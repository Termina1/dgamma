module DGamma.L2R80RestoredYieldSplit

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R76NativePacketRemove
import DGamma.L2R77NativePacketRetire
import DGamma.L2R78NativePacketFinish
import DGamma.L2R79NativePacketBegin

%default total
%unbound_implicits off

||| Read Root then Child Insert at the actual restored prefix. Keep the
||| four original restored control equations and the literal restored suffix.
export
0 restoredYieldSplit :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  appendTransitions (passagePrefix (reachedPassage actual))
    (MoreTransitions
      (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
        (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
        OInsertTag (passageEarlyRoot (reachedPassage actual)))
      (MoreTransitions
        (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 (ChildOf 2) (smallComponent False))
          OInsertTag (insertEdge (passageNewPacket (reachedPassage actual))))
        (MoreTransitions (packetBegin (newFamily actual) (passageNewPacket (reachedPassage actual)))
          (MoreTransitions (packetFinish (newFamily actual) (passageNewPacket (reachedPassage actual)))
            (MoreTransitions (packetRetire (newFamily actual) (passageNewPacket (reachedPassage actual)))
              (MoreTransitions (packetRemove (newFamily actual) (passageNewPacket (reachedPassage actual)))
                (passageNewSuffix (reachedPassage actual)))))))) =
  restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual)
restoredYieldSplit actual = sym (appendTransitionsAssociative (passagePrefix (reachedPassage actual))
  (MoreTransitions
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
      OInsertTag (passageEarlyRoot (reachedPassage actual))) NoTransitions)
  (appendTransitions (assembledTrace (assembleCoreNative (newFamily actual) (passageNewPacket (reachedPassage actual))))
    (passageNewSuffix (reachedPassage actual))))
