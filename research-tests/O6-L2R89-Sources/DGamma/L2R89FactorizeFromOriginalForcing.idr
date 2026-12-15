module DGamma.L2R89FactorizeFromOriginalForcing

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
import DGamma.L2R72RestoredPassage
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75PacketPrimitiveFactorization
import DGamma.L2R88FactorizeFromPrefixPhases
import DGamma.L2R88PrefixPhasesFromOriginal
import DGamma.L2R89ReleaseFromSelectedForcing

%default total
%unbound_implicits off

||| On a real R72 restoration, selected original forcing supplies the
||| release license; whole original acceptance supplies prefix phase guards.
||| Neither a restored scanner nor an attained seed is an input.
export
factorizeFromOriginalForcing :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual)
    (transitionCount (passagePrefix (reachedPassage actual)) + 5)) ->
  (0 accepted : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) = True) ->
  (admitted : AnchoredPacketMacro actual ** PacketPrimitiveFactorization actual admitted)
factorizeFromOriginalForcing actual forced accepted = factorizeFromPrefixPhases actual
  (releaseFromSelectedForcing actual forced) (prefixPhasesFromOriginal actual accepted)
