module DGamma.L2R81MixedRetainedPrefixQuiet

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R32PhysicalCuts
import DGamma.L2R72RestoredPassage
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R74PacketQuietCuts
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R81TakeReleaseQuiet

%default total
%unbound_implicits off

||| Every retained leading piece is literally a piece of the original
||| native core. Inherit those source observations via the exact split.
export
0 mixedRetainedPrefixQuiet :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> {slot : Fin 4} -> (cut : MixedPacketCut actual slot) ->
  (seed : Component Bool (\_ => Unit) Unit String) ->
  ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed
    (passagePrefix (reachedPassage actual)) (segmentLeft cut)
mixedRetainedPrefixQuiet actual cut seed = takeReleaseQuiet (segmentLeft cut) {tail = segmentRight cut}
  (replace {p = \suffix => ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed
    (passagePrefix (reachedPassage actual)) suffix}
    (trans (appendNoTransitionsRight (assembledTrace (assembleCoreNative (oldFamily actual) (passageOldPacket (reachedPassage actual)))))
      (sym (segmentExact cut)))
    (packetQuietCuts (oldFamily actual) (passageOldPacket (reachedPassage actual)) seed
      (passagePrefix (reachedPassage actual)) NoTransitions (\_ => NativeCutEnd)))
