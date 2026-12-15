module DGamma.L2R89FactorizeAtObservedOriginalBirth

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
import DGamma.L2R72ResearchTrail
import DGamma.L2R72RestoredPassage
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75PacketPrimitiveFactorization
import DGamma.L2R89FactorizeFromOriginalForcing
import DGamma.L2R89SameOriginalScannerTrail

%default total
%unbound_implicits off

||| Identify the assembly's selected old coordinate with the actual
||| original birth by observation. Only a positive comparison transports
||| selected forcing. A mismatch is separate from replay refusal.
export
factorizeAtObservedOriginalBirth :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) ->
  (actual : RestoredPassage run root comp newEnd) ->
  (native : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (researchTrail native)
    (locatedActionOrdinal birth)) ->
  (0 accepted : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (researchTrail native) = True) ->
  Either (Not (transitionCount (passagePrefix (reachedPassage actual)) + 5 = locatedActionOrdinal birth))
    (admitted : AnchoredPacketMacro actual ** PacketPrimitiveFactorization actual admitted)
factorizeAtObservedOriginalBirth birth actual native forced accepted =
  case decEq @{fst fixtureDictionaries} (transitionCount (passagePrefix (reachedPassage actual)) + 5) (locatedActionOrdinal birth) of
    No apart => Left apart
    Yes same => Right (factorizeFromOriginalForcing actual (moveForce same)
      (replace {p = \trail => phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) trail = True}
        (sameOriginalScannerTrail actual native) accepted))
  where
    0 moveForce : (0 same : transitionCount (passagePrefix (reachedPassage actual)) + 5 = locatedActionOrdinal birth) ->
      ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual)
        (transitionCount (passagePrefix (reachedPassage actual)) + 5)
    moveForce same = replace {p = \trail => ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail
      (transitionCount (passagePrefix (reachedPassage actual)) + 5)} (sameOriginalScannerTrail actual native)
      (replace {p = ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (researchTrail native)} (sym same) forced)
