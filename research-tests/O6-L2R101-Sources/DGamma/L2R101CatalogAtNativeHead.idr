module DGamma.L2R101CatalogAtNativeHead

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R26WordBirth

%default total
%unbound_implicits off

||| One literal native edge contributes the deployed R5 classifier result.
export
0 catalogAtNativeHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, z : SystemState name key value world error} -> (offset : Nat) ->
  (edge : Transition a b) -> (tail : Transitions b z) ->
  scanRootCatalog offset (nativeTrailOfChain (MoreTransitions edge tail)) =
    rootCatalogStep offset (transitionAction edge) (scanRootCatalog (S offset) (nativeTrailOfChain tail))
catalogAtNativeHead offset (Fired _ _ _ _ _) tail = Refl
