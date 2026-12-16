module DGamma.L2R75TryMixedPacket

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.Coeffects
import DGamma.L2R2SmallStates
import DGamma.L2R72CheckedAt
import DGamma.L2R75ReplayRejection
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R72AttemptRootInsert
import DGamma.L2R72RootInsertTrial
import DGamma.L2R72EliminateRootTrial
import DGamma.L2R75ReadMixedPacketCut
import DGamma.L2R75ReplayRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketRefusal

%default total
%unbound_implicits off

||| The interior Root is attempted at the real old cut. Only on checked
||| success do we re-execute each actual remaining packet action/tag, then
||| each actual reached suffix action/tag. No state is supplied by a caller.
export
tryMixedPacket :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (slot : Fin 4) ->
  Either (MixedPacketRefusal actual slot) (MixedPacketRead actual slot)
tryMixedPacket actual slot = atCut (readMixedPacketCut actual slot)
  where
    atCut : (cut : MixedPacketCut actual slot) -> Either (MixedPacketRefusal actual slot) (MixedPacketRead actual slot)
    atCut cut = eliminateRootTrial {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries}
      {root = passageRoot (reachedPassage actual)} {comp = passageComponent (reachedPassage actual)} {before = segmentState cut}
      (\_ => Either (MixedPacketRefusal actual slot) (MixedPacketRead actual slot))
      (\row, found => Left (MixedNamePresent {actual} {slot} cut row found))
      (\absent, refused => Left (MixedInsertRefused {actual} {slot} cut absent refused))
      (\next, absent, checked =>
        case replayRequests (fst fixtureDictionaries) (snd fixtureDictionaries) next (nativeRequests (segmentRight cut)) of
          Left refusal => Left (MixedCoreRefused {actual} {slot} cut next checked refusal)
          Right core => case replayRequests (fst fixtureDictionaries) (snd fixtureDictionaries)
            (replayedEnd core) (nativeRequests (passageNewSuffix (reachedPassage actual))) of
              Left refusal => Left (MixedSuffixRefused {actual} {slot} cut next checked core refusal)
              Right suffix => Right (MkMixedPacketRead {actual} {slot} cut next absent checked core suffix))
      (attemptRootInsert (fst fixtureDictionaries) (snd fixtureDictionaries)
        (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) (segmentState cut))
