module DGamma.L2R78FinishLegRefusal

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R5RootCatalog
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75MixedPacketRefusal
import DGamma.L2R75PrimitivePacketLeg
import DGamma.L2R75TapePhaseEvidence
import DGamma.L2R77FirstTwoPacketLegs
import DGamma.L2R77RankedNativeLex
import DGamma.L2R77RankLexRefusal
import DGamma.L2R78FinishPairPrefix
import DGamma.L2R78FinishPrefixTrail
import DGamma.L2R78RetainedFinish

%default total
%unbound_implicits off

||| Distinguish the three potential refusals on the actual third route.
||| A rejected phase or rank keeps the tape(s) it was tested on.
public export
data FinishLegRefusal :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  RestoredPassage run root comp newEnd -> Type where
  FinishReplayRefused :
    {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
    {actual : RestoredPassage run root comp newEnd} ->
    MixedPacketRefusal actual (FS FZ) -> FinishLegRefusal actual
  FinishPhaseRefused :
    {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
    {actual : RestoredPassage run root comp newEnd} ->
    (two : MixedPacketRead actual (FS FZ)) ->
    (0 rejected : Not (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail two) = True)) ->
    FinishLegRefusal actual
  FinishRankRefused :
    {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
    {actual : RestoredPassage run root comp newEnd} ->
    (three : MixedPacketRead actual (FS (FS FZ))) -> (two : MixedPacketRead actual (FS FZ)) ->
    RankLexRefusal -> FinishLegRefusal actual
