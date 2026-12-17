module DGamma.L2R75AssessPacketInteriors

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75NativeRequests
import DGamma.L2R72RestoredPassage
import Data.DPair
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75CheckedMixedPacket
import DGamma.L2R75MixedPacketRefusal
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75AssessMixedPacket

%default total
%unbound_implicits off

||| On success all four slots independently reached a native tape and
||| passed its whole phase scan. Otherwise only the first actual refusal
||| is reported, without judging later (unrun) cuts. Even four successes
||| supply no adjacent-square or per-leg transport proofs.
export
assessPacketInteriors :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  Either (slot : Fin 4 ** Either (MixedPacketRefusal actual slot)
    (middle : MixedPacketRead actual slot **
      Not (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle) = True)))
    ((slot : Fin 4) -> CheckedMixedPacket actual slot)
assessPacketInteriors actual = case assessMixedPacket actual FZ of
  Left refused => Left (FZ ** Left refused)
  Right (Left refused) => Left (FZ ** Right refused)
  Right (Right one) => case assessMixedPacket actual (FS FZ) of
    Left refused => Left (FS FZ ** Left refused)
    Right (Left refused) => Left (FS FZ ** Right refused)
    Right (Right two) => case assessMixedPacket actual (FS (FS FZ)) of
      Left refused => Left (FS (FS FZ) ** Left refused)
      Right (Left refused) => Left (FS (FS FZ) ** Right refused)
      Right (Right three) => case assessMixedPacket actual (FS (FS (FS FZ))) of
        Left refused => Left (FS (FS (FS FZ)) ** Left refused)
        Right (Left refused) => Left (FS (FS (FS FZ)) ** Right refused)
        Right (Right four) => Right (select one two three four)
  where
    select : CheckedMixedPacket actual FZ -> CheckedMixedPacket actual (FS FZ) ->
      CheckedMixedPacket actual (FS (FS FZ)) -> CheckedMixedPacket actual (FS (FS (FS FZ))) ->
      (slot : Fin 4) -> CheckedMixedPacket actual slot
    select one _ _ _ FZ = one
    select _ two _ _ (FS FZ) = two
    select _ _ three _ (FS (FS FZ)) = three
    select _ _ _ four (FS (FS (FS FZ))) = four
