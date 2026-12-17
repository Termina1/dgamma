module DGamma.L2R90FactorizeUniqueScreenedCut

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ResearchTrail
import DGamma.L2R72ScreenedRootTrial
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75PacketPrimitiveFactorization
import DGamma.L2R89ScreenedInsertRefusal
import DGamma.L2R89UseScreenedOriginalCut
import DGamma.L2R90CutRestoration
import DGamma.L2R90FactorizeAtCut
import DGamma.L2R90OriginalRootApartFromChild
import DGamma.L2R90RestoreAtCheckedRoot

%default total
%unbound_implicits off

||| On the original insertion-unique tape, a successful exact early trial
||| needs no further packet, suffix or coordinate check. Screen and Insert
||| are still distinct: original occupancy and evaluator refusals remain.
export
factorizeUniqueScreenedCut :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  (root : Nat) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  {prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)} ->
  (screened : ScreenedRootTrial (fst fixtureDictionaries) (snd fixtureDictionaries) root comp birth prior ordinal) ->
  (old : OriginalPacketCut root comp birth (physicalCut screened)) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) run) ->
  (native : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (researchTrail native) (locatedActionOrdinal birth)) ->
  (0 accepted : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (researchTrail native) = True) ->
  Either (ScreenedInsertRefusal root comp (cutState (physicalCut screened)))
    (destination : SystemState Nat Bool (\_ => Unit) Unit String **
      (restored : CutRestoration run root comp (physicalCut screened) destination **
        Subset (admitted : AnchoredPacketMacro (cutActual restored) ** PacketPrimitiveFactorization (cutActual restored) admitted)
          (\_ => (runtimeSnapshot last = runtimeSnapshot destination,
            registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} last = True,
            registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} destination = True))))
factorizeUniqueScreenedCut root comp birth screened old unique native forced accepted =
  useScreenedOriginalCut birth screened old (\early, _, _, inserted => afterInsert early inserted)
  where
    afterInsert : (early : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 inserted : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
        (OInsert root Root comp) (cutState (physicalCut screened)) = Just (OInsertTag, early)) ->
      (destination : SystemState Nat Bool (\_ => Unit) Unit String **
        (restored : CutRestoration run root comp (physicalCut screened) destination **
          Subset (admitted : AnchoredPacketMacro (cutActual restored) ** PacketPrimitiveFactorization (cutActual restored) admitted)
            (\_ => (runtimeSnapshot last = runtimeSnapshot destination,
              registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} last = True,
              registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} destination = True))))
    afterInsert early inserted = case restoreAtCheckedRoot root comp birth (physicalCut screened) old
        (originalRootApartFromChild birth (physicalCut screened) old unique) early inserted of
      (destination ** Element restored evidence) => (destination ** (restored ** Element
        (factorizeAtCut birth (physicalCut screened) old restored native forced accepted) evidence))
