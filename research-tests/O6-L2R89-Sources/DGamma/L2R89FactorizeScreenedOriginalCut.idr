module DGamma.L2R89FactorizeScreenedOriginalCut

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
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PacketRestoreFailure
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ReachedPacket
import DGamma.L2R72ReachedSuffix
import DGamma.L2R72ResearchTrail
import DGamma.L2R72RestoredPassage
import DGamma.L2R72ScreenedRootTrial
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75PacketPrimitiveFactorization
import DGamma.L2R89ContinueCheckedInsert
import DGamma.L2R89FactorizeAssembledPassage
import DGamma.L2R89ScreenedInsertRefusal
import DGamma.L2R89UseScreenedOriginalCut

%default total
%unbound_implicits off

||| Compose the independently checked stages on an already observed
||| screened trial and its identical original cut. No earlier trial or
||| replay is repeated. Keep Insert, replay, and coordinate failures
||| distinct; a successful factorization refers to the returned assembly.
export
factorizeScreenedOriginalCut :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  (root : Nat) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  {prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)} ->
  (screened : ScreenedRootTrial (fst fixtureDictionaries) (snd fixtureDictionaries) root comp birth prior ordinal) ->
  (old : OriginalPacketCut root comp birth (physicalCut screened)) ->
  (native : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (researchTrail native) (locatedActionOrdinal birth)) ->
  (0 accepted : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (researchTrail native) = True) ->
  Either (ScreenedInsertRefusal root comp (cutState (physicalCut screened)))
    (Either PacketRestoreFailure
      (destination : SystemState Nat Bool (\_ => Unit) Unit String **
        (actual : RestoredPassage run root comp destination **
          Either (Not (transitionCount (passagePrefix (reachedPassage actual)) + 5 = locatedActionOrdinal birth))
            (admitted : AnchoredPacketMacro actual ** PacketPrimitiveFactorization actual admitted))))
factorizeScreenedOriginalCut root comp birth screened old native forced accepted =
  useScreenedOriginalCut birth screened old (\early, _, _, inserted =>
    continueCheckedInsert birth (physicalCut screened) old early inserted (\packet, suffix, checked =>
      (suffixEnd suffix ** factorizeAssembledPassage root comp birth (physicalCut screened) old
        early checked packet suffix native forced accepted)))
