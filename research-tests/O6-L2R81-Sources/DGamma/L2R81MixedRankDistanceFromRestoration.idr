module DGamma.L2R81MixedRankDistanceFromRestoration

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
import DGamma.L2R74QuietExtension
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R81MixedPhysicalCatalogJoin
import DGamma.L2R81CatalogCoordinateAtRank
import DGamma.L2R81MixedSelectedDistanceFromRestoration

%default total
%unbound_implicits off

||| Project the exact selected native coordinate at the shared earlier
||| catalog length. This requires quietness, not a successful rank guard.
export
0 mixedRankDistanceFromRestoration :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} -> (0 admitted : AnchoredPacketMacro actual) ->
  (middle : MixedPacketRead actual slot) ->
  (0 quiet : QuietExtension (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefix (reachedPassage actual)) (mixedPacketTape middle)) ->
  head' (drop (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual))))
    (map (\row => rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle)
      (catalogOrdinal row)) (scanRootCatalog 0 (mixedPacketTrail middle)))) =
  Just (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (transitionCount (passagePrefix (reachedPassage actual))) + S (finToNat slot))
mixedRankDistanceFromRestoration {actual} {slot} admitted middle quiet = case mixedPhysicalCatalogJoin middle of
  (later ** exact) => trans (catalogCoordinateAtRank
    (\row => rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail middle) (catalogOrdinal row))
    (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual)))
    (MkRootCatalogEntry (transitionCount (passagePrefix (reachedPassage actual)) + S (finToNat slot))
      (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual))) later
    (scanRootCatalog 0 (mixedPacketTrail middle)) exact)
    (cong Just (mixedSelectedDistanceFromRestoration admitted middle quiet))
