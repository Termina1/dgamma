module DGamma.L2R77CatalogAcrossCut

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R26WordBirth
import DGamma.L2R32PrefixCausality

%default total
%unbound_implicits off

||| Split the real native scan at a supplied physical cut identity. The
||| prefix catalog is generated from that exact retained tape.
export
0 catalogAcrossCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, final : SystemState name key value world error} ->
  {whole : Transitions first final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (component : Component key value world error) ->
  (0 before : Transitions first cut) -> (0 afterCut : Transitions cut final) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  (0 split : appendTransitions before afterCut = whole) ->
  scanRootCatalog 0 trail = scanRootCatalog 0 (nativeTrailOfChain before) ++
    scanRootCatalog (transitionCount before) (nativeTrailOfChain afterCut)
catalogAcrossCut ne ke component before afterCut trail Refl =
  catalogOnNativeAppend ne ke component (nativeTrailOfChain before) (nativeTrailOfChain afterCut) trail
