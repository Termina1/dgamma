module DGamma.L2R81OriginalRankDistanceFromRestoration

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
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R72OriginalPacketTape
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R74OldCatalogSplit
import DGamma.L2R74OldPacketTrail
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R81CatalogCoordinateAtRank
import DGamma.L2R81OriginalDistanceFromRestoration

%default total
%unbound_implicits off

||| Use the established unary original catalog split to locate the exact
||| old coordinate at the same physical rank as the restored one.
export
0 originalRankDistanceFromRestoration :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (0 admitted : AnchoredPacketMacro actual) ->
  head' (drop (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual))))
    (map (\row => rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) (catalogOrdinal row))
      (scanRootCatalog 0 (originalMacroTrail actual)))) =
  Just (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (transitionCount (passagePrefix (reachedPassage actual))) + 5)
originalRankDistanceFromRestoration actual@(MkRestoredPassage oldStates newStates passage Refl _ _ square) admitted = trans
  (catalogCoordinateAtRank (\row => rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries)
    (oldPacketTrail oldStates newStates passage) (catalogOrdinal row)) (scanRootCatalog 0 (passagePrefixTrail passage))
    (MkRootCatalogEntry (transitionCount (passagePrefix passage) + 5) (passageRoot passage) (passageComponent passage))
    (scanRootCatalog (S (transitionCount (passagePrefix passage) + 5)) (oldRemainderTrail square))
    (scanRootCatalog 0 (oldPacketTrail oldStates newStates passage)) (oldCatalogSplit oldStates newStates passage square))
  (cong Just (originalDistanceFromRestoration actual admitted))
