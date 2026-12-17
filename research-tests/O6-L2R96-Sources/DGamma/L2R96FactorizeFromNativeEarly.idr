module DGamma.L2R96FactorizeFromNativeEarly

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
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
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75PacketPrimitiveFactorization
import DGamma.L2R89OriginalCutProximity
import DGamma.L2R90CutRestoration
import DGamma.L2R90FactorizeAtCut
import DGamma.L2R90OriginalRootApartFromChild
import DGamma.L2R90RestoreAtCheckedRoot
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R96FurnishedCutExcludesShapeRefusal
import DGamma.L2R96RunAtFurnishedCut

%default total
%unbound_implicits off

||| Factorize the furnished original packet starting with R95's actual
||| early Root result. The original suffix grammar is still a separate
||| field of old; the full original trail, selected forcing and scanner
||| acceptance are inputs, not consequences of R95's cut screen.
export
factorizeFromNativeEarly :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  (root : Nat) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> (ordinal : Nat) ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) run) ->
  (0 prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)) ->
  (native : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
    (researchTrail native) (locatedActionOrdinal birth)) ->
  (0 accepted : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (researchTrail native) = True) ->
  (destination : SystemState Nat Bool (\_ => Unit) Unit String **
    (restored : CutRestoration run root comp cut destination **
      Subset (admitted : AnchoredPacketMacro (cutActual restored) ** PacketPrimitiveFactorization (cutActual restored) admitted)
        (\_ => (LT ordinal (locatedActionOrdinal birth),
          DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit)
            (fst fixtureDictionaries) (snd fixtureDictionaries) comp ordinal prior = True,
          runtimeSnapshot last = runtimeSnapshot destination,
          registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} last = True,
          registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} destination = True))))
factorizeFromNativeEarly root comp birth ordinal cut old unique prior native forced accepted =
  case runAtFurnishedCut birth cut old unique prior of
    Left refusal => void (furnishedCutExcludesShapeRefusal birth cut old refusal)
    Right (Element early evidence) =>
      case restoreAtCheckedRoot root comp birth cut old
          (originalRootApartFromChild birth cut old unique) early (snd evidence) of
        (destination ** Element restored endpoints) =>
          (destination ** (restored ** Element (factorizeAtCut birth cut old restored native forced accepted)
            (earlier, fst evidence, fst endpoints, fst (snd endpoints), snd (snd endpoints))))
  where
    0 gap : (i : Nat) -> LT i (i + 5)
    gap Z = LTESucc LTEZero
    gap (S i) = LTESucc (gap i)

    0 earlier : LT ordinal (locatedActionOrdinal birth)
    earlier = replace {p = LT ordinal} (originalCutProximity birth cut old) (gap ordinal)
