module DGamma.L2R110CatalogOnNative

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R26WordBirth
import DGamma.L2R75NativeRequests
import DGamma.L2R109CatalogRequests

%default total
%unbound_implicits off

||| Equality of the native scanner's catalog and the exact request view
||| on the literal common prefix. This does not fire any request.
export
0 catalogOnNative : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, z : SystemState name key value world error} -> (tape : Transitions a z) -> (offset : Nat) ->
  scanRootCatalog offset (nativeTrailOfChain tape) = catalogRequests offset (nativeRequests tape)
catalogOnNative NoTransitions offset = Refl
catalogOnNative (MoreTransitions (Fired ne ke op tag checked) tail) offset =
  cong (rootCatalogStep offset op) (catalogOnNative tail (S offset))
