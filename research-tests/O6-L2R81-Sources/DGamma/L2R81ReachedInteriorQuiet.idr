module DGamma.L2R81ReachedInteriorQuiet

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R74QuietExtension
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75CheckedMixedPacket
import DGamma.L2R77FirstTwoPacketLegs
import DGamma.L2R78RetainedFinish
import DGamma.L2R78FirstThreePacketLegs
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79FirstFourPacketLegs
import DGamma.L2R80YieldIntermediates
import DGamma.L2R81MixedYieldQuietExtension
import DGamma.L2R81MixedTwoQuietExtension
import DGamma.L2R81MixedThreeQuietExtension
import DGamma.L2R81MixedFourQuietExtension

%default total
%unbound_implicits off

||| All four *already reached* interior tapes are quiet after the actual
||| common prefix. Each case uses its own checked Remove's retired row.
export
0 reachedInteriorQuiet :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (completed : FirstFourPacketLegs actual) -> (slot : Fin 4) ->
  QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix (reachedPassage actual))
    (mixedPacketTape (interiorRead (yieldIntermediates completed slot)))
reachedInteriorQuiet completed FZ = mixedYieldQuietExtension (reachedOne completed) (exactBeginReplay completed)
reachedInteriorQuiet completed (FS FZ) = mixedTwoQuietExtension (reachedThree (firstTwoLegs (firstThreeLegs completed)))
  (reachedTwo (firstThreeLegs completed)) (exactFinishReplay (firstThreeLegs completed))
reachedInteriorQuiet completed (FS (FS FZ)) = mixedThreeQuietExtension (reachedFour (firstTwoLegs (firstThreeLegs completed)))
  (reachedThree (firstTwoLegs (firstThreeLegs completed)))
reachedInteriorQuiet completed (FS (FS (FS FZ))) = mixedFourQuietExtension (reachedFour (firstTwoLegs (firstThreeLegs completed)))
