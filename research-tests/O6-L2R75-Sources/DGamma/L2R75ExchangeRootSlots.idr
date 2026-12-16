module DGamma.L2R75ExchangeRootSlots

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
import DGamma.L2R75OldPacketRoot
import DGamma.L2R75NewPacketRoot

%default total
%unbound_implicits off

||| The two concrete located occurrences sit at c+5 and c, with c the
||| count of the very same shared prefix, not a catalog rank.
export
0 exchangeRootSlots :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (locatedActionOrdinal (oldPacketRoot actual) = transitionCount (passagePrefix (reachedPassage actual)) + 5,
   locatedActionOrdinal (newPacketRoot actual) = transitionCount (passagePrefix (reachedPassage actual)))
exchangeRootSlots (MkRestoredPassage oldStates newStates passage _ _ _ _) =
  (trans (releaseAppendCount (passagePrefix passage) (assembledTrace (assembleCoreNative oldStates (passageOldPacket passage))))
    (cong (transitionCount (passagePrefix passage) +) (assembledCount (assembleCoreNative oldStates (passageOldPacket passage)))), Refl)
