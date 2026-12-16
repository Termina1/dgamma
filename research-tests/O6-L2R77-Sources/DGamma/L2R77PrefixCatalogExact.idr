module DGamma.L2R77PrefixCatalogExact

import Data.List
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R26WordBirth
import DGamma.L2R32PrefixCausality

%default total
%unbound_implicits off

||| A runtime trail and an erased structural reification of the same
||| indexed tape generate the same complete prefix catalog.
export
0 prefixCatalogExact : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut : SystemState name key value world error} -> {pre : Transitions first cut} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  scanRootCatalog 0 trail = scanRootCatalog 0 (nativeTrailOfChain pre)
prefixCatalogExact trail = cong (scanRootCatalog 0) (nativeResearchTapeExact trail)
