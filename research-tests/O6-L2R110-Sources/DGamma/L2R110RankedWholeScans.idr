module DGamma.L2R110RankedWholeScans

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R10PhaseScan
import DGamma.L2R77RankedNativeLex

%default total
%unbound_implicits off

||| Evidence on the literal scanner inputs, not an admission or a schedule.
||| The rank is the number of roots in the shared physical prefix.
public export
record RankedWholeScans {name, key, world, error : Type} {value : key -> Type}
    (ne : DecEq name) (ke : DecEq key)
    {0 a, mid, z, end : SystemState name key value world error}
    {0 past : Transitions a mid} {0 original : Transitions a z} {0 reached : Transitions a end}
    (0 base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past)
    (0 left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value original)
    (0 right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value reached)
    (root : name) (moving : Component key value world error) (cut : Nat) where
  constructor ScansRanked
  0 originalRow : head' (drop (length (scanRootCatalog 0 base)) (scanRootCatalog 0 left)) = Just (MkRootCatalogEntry (cut + 5) root moving)
  0 reachedRow : head' (drop (length (scanRootCatalog 0 base)) (scanRootCatalog 0 right)) = Just (MkRootCatalogEntry cut root moving)
  0 sharedAnchor : Nat
  0 sourceAnchor : anchorOf ne ke left (cut + 5) = Just sharedAnchor
  0 reachedAnchor : anchorOf ne ke right cut = Just sharedAnchor
  0 sharedTarget : targetPosition ne ke left (cut + 5) = targetPosition ne ke right cut
  0 sourceForced : ForcedOnTrace ne ke left (cut + 5)
  0 reachedForced : ForcedOnTrace ne ke right cut
  0 sourcePhase : phaseScanOk ne ke left = True
  0 reachedPhase : phaseScanOk ne ke right = True
  0 earlierCoordinates : (row : RootCatalogEntry name key world error value) ->
    (0 member : Elem row (scanRootCatalog 0 base)) ->
    rootDistance ne ke left (catalogOrdinal row) = rootDistance ne ke right (catalogOrdinal row)
  0 exactDropFive : rootDistance ne ke left (cut + 5) = rootDistance ne ke right cut + 5
  0 rankedMovement : RankedNativeLex ne ke left right root (length (scanRootCatalog 0 base))
