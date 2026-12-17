module DGamma.L2R91FixedFiberViewDecision

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R91FixedCommittedDecision
import DGamma.L2R91FixedProviderViewDecision

%default total
%unbound_implicits off

||| Compare only the view test of this very row at this very registry.
||| An inactive row needs no view; all three resident view forms use the
||| same checked provider-stability and committed-resolution conjuncts.
export
0 fixedFiberViewDecision : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nl, nr : DecEq name) -> (kl, kr : DecEq key) -> (row : Fiber name key value world error) ->
  (cells : Registry name key value world error) ->
  fiberViewInvariant @{nl} @{kl} {name} {key} {world} {error} {value} row cells =
  fiberViewInvariant @{nr} @{kr} {name} {key} {world} {error} {value} row cells
fixedFiberViewDecision {name} {key} {world} {error} {value} nl nr kl kr (MkFiber component parent retired table life) cells =
  inspect life
  where
    0 sameView : (deps : List key) -> (view : View name deps) ->
      viewBindingsInvariant @{nl} @{kl} {name} {key} {world} {error} {value} deps view cells =
      viewBindingsInvariant @{nr} @{kr} {name} {key} {world} {error} {value} deps view cells
    sameView deps view = cong2 (\a, b => a && isJust b) (fixedProviderViewDecision nl nr view cells)
      (fixedCommittedDecision nl nr kl kr deps view cells)

    0 inspect : (selected : Lifecycle key value world error name (dependencies (componentDependencies component))
      (componentProvisions component)) ->
      fiberViewInvariant @{nl} @{kl} {name} {key} {world} {error} {value} (MkFiber component parent retired table selected) cells =
      fiberViewInvariant @{nr} @{kr} {name} {key} {world} {error} {value} (MkFiber component parent retired table selected) cells
    inspect (Inactive _) = Refl
    inspect (Reloading _ _ view) = sameView (dependencies (componentDependencies component)) view
    inspect (Active _ view) = sameView (dependencies (componentDependencies component)) view
    inspect (Unloading _ view _) = sameView (dependencies (componentDependencies component)) view
