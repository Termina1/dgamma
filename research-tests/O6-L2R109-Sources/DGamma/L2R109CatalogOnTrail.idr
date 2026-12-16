module DGamma.L2R109CatalogOnTrail

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R72ResearchTrail
import DGamma.L2R75NativeRequests
import DGamma.L2R109CatalogRequests

%default total
%unbound_implicits off

||| Relate the request projection to the existing native catalog scanner
||| on that very availability witness. Neither scan invokes an action.
export
0 catalogOnTrail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  (trail : DGamma.CP3.AvailabilityTrace name key world error value tape) -> (offset : Nat) ->
  scanRootCatalog offset (researchTrail trail) = catalogRequests offset (nativeRequests tape)
catalogOnTrail (DGamma.CP3.AvailabilityEnd _) offset = Refl
catalogOnTrail (DGamma.CP3.AvailabilityStep source (Fired ne ke op tag checked) _ later) offset =
  cong (rootCatalogStep offset op) (catalogOnTrail later (S offset))
