module DGamma.L2R81ReachedInteriorRankDistance

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75CheckedMixedPacket
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R79FirstFourPacketLegs
import DGamma.L2R80YieldIntermediates
import DGamma.L2R81ReachedInteriorQuiet
import DGamma.L2R81MixedRankDistanceFromRestoration

%default total
%unbound_implicits off

||| The uniform displacement law reads the actual coordinate at the
||| physical shared prefix rank, not just a scalar at a queried name.
export
0 reachedInteriorRankDistance :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) ->
  (completed : FirstFourPacketLegs actual) -> (slot : Fin 4) ->
  head' (drop (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual))))
    (map (\row => rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (interiorRead (yieldIntermediates completed slot)))
      (catalogOrdinal row)) (scanRootCatalog 0 (mixedPacketTrail (interiorRead (yieldIntermediates completed slot)))))) =
  Just (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (transitionCount (passagePrefix (reachedPassage actual))) + S (finToNat slot))
reachedInteriorRankDistance admitted completed slot = mixedRankDistanceFromRestoration admitted
  (interiorRead (yieldIntermediates completed slot)) (reachedInteriorQuiet completed slot)
