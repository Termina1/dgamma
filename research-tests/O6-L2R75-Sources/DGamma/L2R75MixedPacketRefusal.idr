module DGamma.L2R75MixedPacketRefusal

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
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75ReplayRejection

%default total
%unbound_implicits off

||| Failure stays pinned to its actual cut or reached replay source. For
||| core/suffix rejection the preceding checked Root is retained; suffix
||| rejection also retains its entire successful trailing core replay.
public export
data MixedPacketRefusal :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  RestoredPassage run root comp newEnd -> Fin 4 -> Type where
  MixedNamePresent : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
    {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} ->
    (cut : MixedPacketCut actual slot) -> (row : Fiber Nat Bool (\_ => Unit) Unit String) ->
    (0 found : lookupFiber @{fst fixtureDictionaries}
      {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (passageRoot (reachedPassage actual)) (registry (segmentState cut)) = Just row) -> MixedPacketRefusal actual slot
  MixedInsertRefused : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
    {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} ->
    (cut : MixedPacketCut actual slot) ->
    (0 absent : lookupFiber @{fst fixtureDictionaries}
      {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (passageRoot (reachedPassage actual)) (registry (segmentState cut)) = Nothing) ->
    (0 refused : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) (segmentState cut) = Nothing) ->
    MixedPacketRefusal actual slot
  MixedCoreRefused : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
    {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} ->
    (cut : MixedPacketCut actual slot) -> (next : SystemState Nat Bool (\_ => Unit) Unit String) ->
    (0 inserted : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) (segmentState cut) = Just (OInsertTag, next)) ->
    ReplayRejection (fst fixtureDictionaries) (snd fixtureDictionaries) next (nativeRequests (segmentRight cut)) ->
    MixedPacketRefusal actual slot
  MixedSuffixRefused : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
    {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} ->
    (cut : MixedPacketCut actual slot) -> (next : SystemState Nat Bool (\_ => Unit) Unit String) ->
    (0 inserted : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) (segmentState cut) = Just (OInsertTag, next)) ->
    (core : CheckedReplay next (nativeRequests (segmentRight cut))) ->
    ReplayRejection (fst fixtureDictionaries) (snd fixtureDictionaries) (replayedEnd core)
      (nativeRequests (passageNewSuffix (reachedPassage actual))) -> MixedPacketRefusal actual slot
