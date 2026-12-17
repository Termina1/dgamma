module DGamma.L2R90FactorizeAtCut

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R12PacketContiguity
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ResearchTrail
import DGamma.L2R72RestoredPassage
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75PacketPrimitiveFactorization
import DGamma.L2R89FactorizeFromOriginalForcing
import DGamma.L2R89SameOriginalScannerTrail

import DGamma.L2R89OriginalCutProximity
import DGamma.L2R90CutRestoration

%default total
%unbound_implicits off

||| The same physical cut supplies both ends of the coordinate argument:
||| construction fixed the new prefix count and old proximity identifies
||| the real original birth. Neither equality is tested at runtime.
export
factorizeAtCut :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  (restored : CutRestoration run root comp cut newEnd) ->
  (native : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (researchTrail native)
    (locatedActionOrdinal birth)) ->
  (0 accepted : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (researchTrail native) = True) ->
  (admitted : AnchoredPacketMacro (cutActual restored) ** PacketPrimitiveFactorization (cutActual restored) admitted)
factorizeAtCut birth cut old (MkCutRestoration actual count) native forced accepted =
  factorizeFromOriginalForcing actual moveForce
    (replace {p = \trail => phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) trail = True}
      (sameOriginalScannerTrail actual native) accepted)
  where
    0 coordinate : transitionCount (passagePrefix (reachedPassage actual)) + 5 = locatedActionOrdinal birth
    coordinate = trans (cong (\n => n + 5) count) (originalCutProximity birth cut old)

    0 moveForce : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual)
      (transitionCount (passagePrefix (reachedPassage actual)) + 5)
    moveForce = replace {p = \trail => ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail
      (transitionCount (passagePrefix (reachedPassage actual)) + 5)} (sameOriginalScannerTrail actual native)
      (replace {p = ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (researchTrail native)} (sym coordinate) forced)
