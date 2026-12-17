module DGamma.L2R82NativeCatalogWord

import Data.List
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Iteration
import DGamma.L2R82WordCatalog

%default total
%unbound_implicits off

||| Forget the checked states only for this action-only fold. The exact
||| ordinals, order and component payloads in the resulting rows survive.
export
0 nativeCatalogWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (offset : Nat) -> scanRootCatalog offset trail = wordCatalog offset (nativeActionWord trail)
nativeCatalogWord (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) offset = Refl
nativeCatalogWord (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest later) offset =
  cong (rootCatalogStep offset action) (nativeCatalogWord later (S offset))
