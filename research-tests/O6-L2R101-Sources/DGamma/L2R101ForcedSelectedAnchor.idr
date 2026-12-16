module DGamma.L2R101ForcedSelectedAnchor

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R7Classifier
import DGamma.L2R13ForcedAnchor

%default total
%unbound_implicits off

||| Genuine original forcing is sufficient for a nonempty native anchor.
||| It may come from an earlier seed, so no own-keyedness is assumed.
export
0 forcedSelectedAnchor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, z : SystemState name key value world error} -> {old : Transitions first z} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (row : RootCatalogEntry name key world error value) ->
  (0 actual : ForcedOnTrace ne ke left (catalogOrdinal row)) ->
  (anchor : Nat ** anchorOf ne ke left (catalogOrdinal row) = Just anchor)
forcedSelectedAnchor ne ke left row actual = observe
  (any (\seed => catalogOrdinal seed <= catalogOrdinal row && keyForcedOrdinal ne ke left (catalogOrdinal seed)) (scanRootCatalog 0 left)) Refl
  where
    0 observe : (seen : Bool) -> (0 read : any (\seed => catalogOrdinal seed <= catalogOrdinal row &&
      keyForcedOrdinal ne ke left (catalogOrdinal seed)) (scanRootCatalog 0 left) = seen) ->
      (anchor : Nat ** anchorOf ne ke left (catalogOrdinal row) = Just anchor)
    observe seen read = forcedAnchorJust ne ke left (catalogOrdinal row) seen read
      (classifyForcedComplete ne ke left row seen read actual)
