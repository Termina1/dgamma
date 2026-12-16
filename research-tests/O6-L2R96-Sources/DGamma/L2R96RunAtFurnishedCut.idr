module DGamma.L2R96RunAtFurnishedCut

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R10OrdinalData
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanSpine
import DGamma.L2R95RunNativeScreenedRoot
import DGamma.L2R96CheckedEarlyAtConfiguredEdge
import DGamma.L2R96UniqueAtOriginalLateEdge

%default total
%unbound_implicits off

||| Use the literal R95 outcome at the furnished cut. The shape refusal
||| is unchanged; the success retains its early state and exact equation.
export
runAtFurnishedCut :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) run) ->
  (0 prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)) ->
  Either (PacketSpineFailure (Just ChildBirth) (cutSuffix cut))
    (Subset (SystemState Nat Bool (\_ => Unit) Unit String) (\early =>
      (DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit)
         (fst fixtureDictionaries) (snd fixtureDictionaries) comp ordinal prior = True,
       checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
         (OInsert root Root comp) (cutState cut) = Just (OInsertTag, early))))
runAtFurnishedCut birth cut old unique prior =
  case runNativeScreenedRoot birth cut prior {initialName = fst fixtureDictionaries}
      {initialKey = snd fixtureDictionaries} (originalInitialValid old)
      (uniqueAtOriginalLateEdge birth cut old unique) of
    Left refusal => Left refusal
    Right (Element (_, early) evidence) => Right (Element early
      (checkedEarlyAtConfiguredEdge birth cut old prior early evidence))
