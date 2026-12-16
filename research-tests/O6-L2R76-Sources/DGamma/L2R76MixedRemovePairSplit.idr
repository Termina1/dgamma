module DGamma.L2R76MixedRemovePairSplit

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75CheckedReplay
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R76RemovePairPrefix

%default total
%unbound_implicits off

||| Keep the original retained prefix and the exact suffix of the reached
||| mixed tape. The supplied edge decomposition is for its own core replay.
export
0 mixedRemovePairSplit : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  (middle : MixedPacketRead actual (FS (FS (FS FZ)))) ->
  (edge : Transition (mixedInserted middle) (replayedEnd (mixedCoreRest middle))) ->
  (0 exact : replayedTape (mixedCoreRest middle) = MoreTransitions edge NoTransitions) ->
  appendTransitions (removePairPrefix actual (mixedCut middle))
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) OInsertTag
      (mixedRootCheck middle)) (MoreTransitions edge (replayedTape (mixedSuffix middle)))) = mixedPacketTape middle
mixedRemovePairSplit {actual} middle edge exact =
  cong (\core => appendTransitions (removePairPrefix actual (mixedCut middle))
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) OInsertTag
      (mixedRootCheck middle)) (appendTransitions core (replayedTape (mixedSuffix middle))))) (sym exact)
