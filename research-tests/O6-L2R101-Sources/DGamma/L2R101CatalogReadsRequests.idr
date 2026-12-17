module DGamma.L2R101CatalogReadsRequests

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R26WordBirth
import DGamma.L2R75NativeRequests
import DGamma.L2R82WordCatalog

%default total
%unbound_implicits off

||| The deployed R5 root inventory observes the request action, not the
||| native rule tag. Every physical cell still advances the ordinal.
export
0 catalogReadsRequests : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, z : SystemState name key value world error} -> (offset : Nat) -> (run : Transitions a z) ->
  scanRootCatalog offset (nativeTrailOfChain run) = wordCatalog offset (map fst (nativeRequests run))
catalogReadsRequests offset NoTransitions = Refl
catalogReadsRequests offset (MoreTransitions (Fired _ _ op _ _) tail) =
  cong (rootCatalogStep offset op) (catalogReadsRequests (S offset) tail)
