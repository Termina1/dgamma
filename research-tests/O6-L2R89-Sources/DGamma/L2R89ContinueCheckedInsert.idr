module DGamma.L2R89ContinueCheckedInsert

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PacketRestoreFailure
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ReachedPacket
import DGamma.L2R72ReachedSuffix
import DGamma.L2R72ReplayPacket
import DGamma.L2R89ReplaySuffixAtRemoval

%default total
%unbound_implicits off

||| Success continuation of the earlier Insert only. Give its consumer
||| each actual reached stage once, retaining the exact accepted tag at
||| the chosen cut. Packet failures and suffix failures keep local indices.
export
continueCheckedInsert :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} -> {result : Type} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  (early : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 inserted : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert root Root comp) (cutState cut) = Just (OInsertTag, early)) ->
  ((packet : ReachedPacket early) ->
    (suffix : ReachedSuffix (fst fixtureDictionaries) (snd fixtureDictionaries) (afterActionOccurrence birth) (childRemoved packet)) ->
    (0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (OInsert root Root comp) (cutState cut) = Just (OInsertTag, early)) -> result) ->
  Either PacketRestoreFailure result
continueCheckedInsert birth cut old early inserted consume = case replayPacket early of
  Left step => Left (PacketCheckFailed step)
  Right packet => case replaySuffixAtRemoval birth {cut} old packet of
    Left offset => Left (SuffixCheckFailed offset)
    Right suffix => Right (consume packet suffix inserted)
