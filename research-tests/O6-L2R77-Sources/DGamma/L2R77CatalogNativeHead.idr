module DGamma.L2R77CatalogNativeHead

import Data.List
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R26WordBirth

%default total
%unbound_implicits off

||| Read the checked native head into the catalog classifier itself.
export
0 catalogNativeHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, mid, final : SystemState name key value world error} ->
  (edge : Transition first mid) -> (0 tail : Transitions mid final) -> (ordinal : Nat) ->
  scanRootCatalog ordinal (nativeTrailOfChain (MoreTransitions edge tail)) =
  rootCatalogStep ordinal (transitionAction edge) (scanRootCatalog (S ordinal) (nativeTrailOfChain tail))
catalogNativeHead (Fired ne ke action tag checked) tail ordinal = Refl
