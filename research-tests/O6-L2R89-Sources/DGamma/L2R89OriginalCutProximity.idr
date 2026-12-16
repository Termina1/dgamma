module DGamma.L2R89OriginalCutProximity

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R11OpaqueCore
import DGamma.L2R18ReleaseInterval
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PacketStates
import DGamma.L2R72PhysicalCut

%default total
%unbound_implicits off

||| The earlier cut of the ORIGINAL birth is exactly five native edges
||| back. This measures its physical split and exact old-core assembly,
||| without normalizing any checked evaluator or restored passage.
export
0 originalCutProximity :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  ordinal + 5 = locatedActionOrdinal birth
originalCutProximity birth cut old = trans (cong (\n => n + 5) (sym (cutCount cut)))
  (trans (sym (cong (transitionCount (cutPrefix cut) +) suffixCount))
    (trans (sym (releaseAppendCount (cutPrefix cut) (cutSuffix cut))) (cong transitionCount (cutSplit cut))))
  where
    0 suffixCount : transitionCount (cutSuffix cut) = 5
    suffixCount = trans (cong transitionCount (sym (exactCrossing old)))
      (assembledCount (assembleCoreNative
        (packetStates (cutState cut) (oldBorn old) (oldOpened old) (oldFinished old) (oldRetired old) (actionBeforeState birth))
        (originalPacket old)))
