module DGamma.L2R92FactorizeOriginalPacket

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
import DGamma.L2R90CutRestoration
import DGamma.L2R91FactorizeOriginalCut
import DGamma.L2R92OriginalPacketCutPositive

%default total
%unbound_implicits off

||| Factorize this furnished original packet without an additional screen
||| premise. R91 still executes the real screen and its one native early
||| Root trial; the packet's positive screen excludes only R91's Left here.
||| The uniqueness, selected forcing and whole original scan stay separate.
export
factorizeOriginalPacket :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  (root : Nat) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> (ordinal : Nat) ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) run) ->
  (prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)) ->
  (native : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (researchTrail native) (locatedActionOrdinal birth)) ->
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
factorizeOriginalPacket root comp birth ordinal cut old unique prior native forced accepted =
  case factorizeOriginalCut root comp birth ordinal cut old unique prior native forced accepted of
    Left blocked => void (blocked (originalPacketCutPositive birth cut old prior))
    Right success => success
