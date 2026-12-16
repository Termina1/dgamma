module DGamma.L2R89FactorizeAssembledPassage

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R12PacketContiguity
import DGamma.L2R72AssembleRestoredPassage
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ReachedPacket
import DGamma.L2R72ReachedSuffix
import DGamma.L2R72ResearchTrail
import DGamma.L2R72RestoredPassage
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75PacketPrimitiveFactorization
import DGamma.L2R89FactorizeAtObservedOriginalBirth

%default total
%unbound_implicits off

||| Success consumer of the reached replay stages. Run the literal R72
||| assembly once; both the reported passage and factorization (if the
||| ordinal observation agrees) refer to that one result.
export
factorizeAssembledPassage :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  (root : Nat) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  (early : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 inserted : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert root Root comp) (cutState cut) = Just (OInsertTag, early)) ->
  (packet : ReachedPacket early) ->
  (suffix : ReachedSuffix (fst fixtureDictionaries) (snd fixtureDictionaries) (afterActionOccurrence birth) (childRemoved packet)) ->
  (native : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (researchTrail native) (locatedActionOrdinal birth)) ->
  (0 accepted : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (researchTrail native) = True) ->
  (actual : RestoredPassage run root comp (suffixEnd suffix) **
    Either (Not (transitionCount (passagePrefix (reachedPassage actual)) + 5 = locatedActionOrdinal birth))
      (admitted : AnchoredPacketMacro actual ** PacketPrimitiveFactorization actual admitted))
factorizeAssembledPassage root comp birth cut old early inserted packet suffix native forced accepted =
  apply (assembleRestoredPassage root comp birth cut old early inserted packet suffix)
  where
    apply : (actual : RestoredPassage run root comp (suffixEnd suffix)) ->
      (same : RestoredPassage run root comp (suffixEnd suffix) **
        Either (Not (transitionCount (passagePrefix (reachedPassage same)) + 5 = locatedActionOrdinal birth))
          (admitted : AnchoredPacketMacro same ** PacketPrimitiveFactorization same admitted))
    apply actual = (actual ** factorizeAtObservedOriginalBirth birth actual native forced accepted)
