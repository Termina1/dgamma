module DGamma.L2R81QuietPrefixDistance

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R31CausalAnchor
import DGamma.L2R74EarlierCoordinates
import DGamma.L2R74QuietExtension

%default total
%unbound_implicits off

||| The earlier coordinate belongs to an actual earlier root row. Test
||| its shared prefix anchor, and compare the full ordered targets.
export
0 quietPrefixDistance : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, pivot, final : SystemState name key value world error} ->
  {past : Transitions first pivot} -> {whole : Transitions first final} ->
  (region : QuietExtension ne ke past whole) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry (scanRootCatalog 0 base)) ->
  rootDistance ne ke full (catalogOrdinal entry) = rootDistance ne ke base (catalogOrdinal entry)
quietPrefixDistance {ne} {ke} region base full entry member = case earlierCoordinates region base full (catalogComponent entry)
    (catalogOrdinal entry) (catalogBirthBeforeEnd base entry member) of
  (_, anchorEq, targetEq) => compare (anchorOf ne ke base (catalogOrdinal entry)) Refl anchorEq targetEq
  where
    0 compare : (seen : Maybe Nat) -> (0 exact : anchorOf ne ke base (catalogOrdinal entry) = seen) ->
      (0 sameAnchor : anchorOf ne ke full (catalogOrdinal entry) = anchorOf ne ke base (catalogOrdinal entry)) ->
      (0 sameTarget : targetPosition ne ke full (catalogOrdinal entry) = targetPosition ne ke base (catalogOrdinal entry)) ->
      rootDistance ne ke full (catalogOrdinal entry) = rootDistance ne ke base (catalogOrdinal entry)
    compare Nothing exact sameAnchor sameTarget = rewrite trans sameAnchor exact in rewrite exact in Refl
    compare (Just _) exact sameAnchor sameTarget = rewrite trans sameAnchor exact in rewrite exact in cong (minus (catalogOrdinal entry)) sameTarget
