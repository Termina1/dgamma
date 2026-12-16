module DGamma.L2R74TargetRowsAgreement

import Data.List
import Data.List.Elem
import Data.Maybe
import DGamma.Calculus
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R74FilterOnMembers
import DGamma.L2R74TargetRows

%default total
%unbound_implicits off

||| Equality of anchors on the exact earlier rows preserves both partition
||| lists, hence both rank and blocker contributions to the selected target.
export
0 targetRowsAgreement : {name, key, world, error : Type} -> {value : key -> Type} ->
  (old, new : Nat -> Maybe Nat) -> (oldSelected, newSelected : Maybe Nat) ->
  (rows : List (RootCatalogEntry name key world error value)) -> (0 chosen : oldSelected = newSelected) ->
  (0 each : (e : RootCatalogEntry name key world error value) -> (0 present : Elem e rows) ->
    old (catalogOrdinal e) = new (catalogOrdinal e)) ->
  targetRows old oldSelected rows = targetRows new newSelected rows
targetRowsAgreement {name} {key} {world} {error} {value} old new oldSelected newSelected rows chosen each =
  cong2 max (cong2 (+) (cong (fromMaybe 0) chosen) (cong length (filterOnMembers (same old oldSelected) (same new newSelected) rows equal)))
    (cong (\different => fromMaybe 0 (lastReleaseCut (map catalogOrdinal different)))
      (filterOnMembers (not . same old oldSelected) (not . same new newSelected) rows (\e, present => cong not (equal e present))))
  where
    same : (Nat -> Maybe Nat) -> Maybe Nat -> RootCatalogEntry name key world error value -> Bool
    same anchor selected e = (==) @{the (Eq (Maybe Nat)) %search} (anchor (catalogOrdinal e)) selected

    0 equal : (e : RootCatalogEntry name key world error value) -> (0 present : Elem e rows) ->
      same old oldSelected e = same new newSelected e
    equal e present = cong2 ((==) @{the (Eq (Maybe Nat)) %search}) (each e present) chosen
