module DGamma.L2R91FactorizeOriginalCut

import Data.DPair
import Data.List
import Data.List.Elem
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
import DGamma.L2R71RootCutPrecheck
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
import DGamma.L2R91RunOriginalScreenedRoot

%default total
%unbound_implicits off

||| Screen this literal physical cut of the selected original insertion.
||| A negative screen is retained. On a positive screen the original
||| packet, original uniqueness and aligned checked prefix license one
||| early Root result; R90 restores and factorizes that very success.
export
factorizeOriginalCut :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  (root : Nat) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> (ordinal : Nat) ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) run) ->
  (prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)) ->
  (native : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (researchTrail native) (locatedActionOrdinal birth)) ->
  (0 accepted : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (researchTrail native) = True) ->
  Either (Not (DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit)
      (fst fixtureDictionaries) (snd fixtureDictionaries) comp ordinal prior = True))
    (destination : SystemState Nat Bool (\_ => Unit) Unit String **
      (restored : CutRestoration run root comp cut destination **
        Subset (admitted : AnchoredPacketMacro (cutActual restored) ** PacketPrimitiveFactorization (cutActual restored) admitted)
          (\_ => (LT ordinal (locatedActionOrdinal birth),
            DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit)
              (fst fixtureDictionaries) (snd fixtureDictionaries) comp ordinal prior = True,
            runtimeSnapshot last = runtimeSnapshot destination,
            registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} last = True,
            registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} destination = True))))
factorizeOriginalCut root comp birth ordinal cut old unique prior native forced accepted =
  case rootCutPrecheck (fst fixtureDictionaries) (snd fixtureDictionaries) root comp birth prior ordinal earlier of
    No blocked => Left blocked
    Yes openCut => case runOriginalScreenedRoot root comp birth cut old unique prior openCut of
      Element early inserted => case restoreAtCheckedRoot root comp birth cut old
          (originalRootApartFromChild birth cut old unique) early inserted of
        (destination ** Element restored evidence) =>
          Right (destination ** (restored ** Element (factorizeAtCut birth cut old restored native forced accepted)
            (earlier, openCut, fst evidence, fst (snd evidence), snd (snd evidence))))
  where
    0 gap : (i : Nat) -> LT i (i + 5)
    gap Z = LTESucc LTEZero
    gap (S i) = LTESucc (gap i)

    0 earlier : LT ordinal (locatedActionOrdinal birth)
    earlier = replace {p = LT ordinal} (originalCutProximity birth cut old) (gap ordinal)
