module DGamma.L2R82CatalogAtTwoEdges

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R32PrefixCausality

%default total
%unbound_implicits off

||| Factor one actual native catalog at a supplied indexed two-edge split.
||| The only chosen component argument belongs to the generic append law;
||| both catalog heads themselves are observed from the actual edges.
export
0 catalogAtTwoEdges : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, mid, afterPair, final : SystemState name key value world error} ->
  {prefixTape : Transitions first cut} -> {tailTape : Transitions afterPair final} ->
  {whole : Transitions first final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value prefixTape) ->
  (edgeA : Transition cut mid) -> (edgeB : Transition mid afterPair) ->
  (tail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value tailTape) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  (0 split : appendTransitions prefixTape (MoreTransitions edgeA (MoreTransitions edgeB tailTape)) = whole) ->
  scanRootCatalog 0 full = scanRootCatalog 0 base ++
    rootCatalogStep (transitionCount prefixTape) (transitionAction edgeA)
      (rootCatalogStep (S (transitionCount prefixTape)) (transitionAction edgeB)
        (scanRootCatalog (S (S (transitionCount prefixTape))) tail))
catalogAtTwoEdges {cut} {mid} {tailTape} ne ke comp base
    (Fired nea kea actionA tagA checkA) (Fired neb keb actionB tagB checkB) tail full Refl =
  catalogOnNativeAppend ne ke comp base
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep cut (Fired nea kea actionA tagA checkA)
      (MoreTransitions (Fired neb keb actionB tagB checkB) tailTape)
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep mid (Fired neb keb actionB tagB checkB) tailTape tail)) full
