module DGamma.L2R89UseScreenedOriginalCut

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R72EliminateRootTrial
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PhysicalCut
import DGamma.L2R72RootInsertTrial
import DGamma.L2R72ScreenedRootTrial
import DGamma.L2R89OriginalCutProximity
import DGamma.L2R89ScreenedInsertRefusal

%default total
%unbound_implicits off

||| Use the generic trial eliminator on the screened cut itself. The
||| original packet must be indexed by that identical PhysicalCut, not
||| by a second cut that only has the same requested ordinal.
export
useScreenedOriginalCut :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} -> {result : Type} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  {prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)} ->
  (screened : ScreenedRootTrial (fst fixtureDictionaries) (snd fixtureDictionaries) root comp birth prior ordinal) ->
  (old : OriginalPacketCut root comp birth (physicalCut screened)) ->
  ((early : SystemState Nat Bool (\_ => Unit) Unit String) ->
    (0 nearby : ordinal + 5 = locatedActionOrdinal birth) ->
    (0 absent : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{fst fixtureDictionaries} root (registry (cutState (physicalCut screened))) = Nothing) ->
    (0 inserted : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (OInsert root Root comp) (cutState (physicalCut screened)) = Just (OInsertTag, early)) -> result) ->
  Either (ScreenedInsertRefusal root comp (cutState (physicalCut screened))) result
useScreenedOriginalCut {root} {comp} {result} birth screened old consume =
  eliminateRootTrial {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} {root} {comp}
    {before = cutState (physicalCut screened)} (\_ => Either (ScreenedInsertRefusal root comp (cutState (physicalCut screened))) result)
    (\row, found => Left (ScreenedRootOccupied {root} {comp} {before = cutState (physicalCut screened)} row found))
    (\absent, rejected => Left (ScreenedRootRuleRejected {root} {comp} {before = cutState (physicalCut screened)} absent rejected))
    (\early, absent, inserted => Right (consume early (originalCutProximity birth (physicalCut screened) old) absent inserted))
    (nativeTrial screened)
