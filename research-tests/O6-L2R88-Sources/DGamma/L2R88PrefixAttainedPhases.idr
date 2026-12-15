module DGamma.L2R88PrefixAttainedPhases

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R10PhaseScan
import DGamma.L2R88PrefixInventoryAnchor

%default total
%unbound_implicits off

||| Only a slot attained as the release maximum of some actual inventory
||| row requires phase acceptance. The guard sees the literal prefix's
||| event owner and history; the witnessing row does not enter the guard.
||| In particular, checking the prefix's own catalog alone is not enough
||| for this API: a row born later may first expose a prefix release.
public export
0 PrefixAttainedPhases : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut : SystemState name key value world error} -> {past : Transitions first cut} ->
  DecEq name -> DecEq key -> DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past ->
  List (RootCatalogEntry name key world error value) -> Type
PrefixAttainedPhases {name} {key} {world} {error} {value} ne ke base rows =
  (slot : Nat) ->
  (0 attained : (query : RootCatalogEntry name key world error value **
    (Elem query rows, prefixInventoryAnchor ne ke base rows (catalogOrdinal query) = Just (S slot)))) ->
  maybe False (\event => maybe False (\actor => phaseReleaseCheck ne actor 0 slot False (phaseEvents ne base)) (fst event))
    (head' (drop slot (phaseEvents ne base))) = True
