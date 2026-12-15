module DGamma.L2R91FixedProviderViewDecision

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R91FixedRegistryLookupDecision

%default total
%unbound_implicits off

||| The stability bit comes from the same observed provider row on either
||| comparison; the remaining check is over the actual view tail.
export
0 fixedProviderViewDecision : {name, key, world, error : Type} -> {value : key -> Type} ->
  (left, right : DecEq name) -> {deps : List key} -> (view : View name deps) ->
  (cells : Registry name key value world error) ->
  viewProvidersInvariant @{left} {key} {world} {error} {value} cells view =
  viewProvidersInvariant @{right} {key} {world} {error} {value} cells view
fixedProviderViewDecision left right EmptyView cells = Refl
fixedProviderViewDecision {name} {key} {world} {error} {value} left right (ProviderView provider rest) cells =
  consume (lookupFiber @{right} {name} {key} {world} {error} {value} provider cells)
    (fixedRegistryLookupDecision left right provider cells) Refl
  where
    0 consume : (seen : Maybe (Fiber name key value world error)) ->
      (0 readL : lookupFiber @{left} {name} {key} {world} {error} {value} provider cells = seen) ->
      (0 readR : lookupFiber @{right} {name} {key} {world} {error} {value} provider cells = seen) ->
      viewProvidersInvariant @{left} {key} {world} {error} {value} cells (ProviderView provider rest) =
      viewProvidersInvariant @{right} {key} {world} {error} {value} cells (ProviderView provider rest)
    consume Nothing readL readR = rewrite readL in rewrite readR in Refl
    consume (Just row) readL readR = rewrite readL in rewrite readR in
      cong (\ok => stableProvider (fiberLifecycle row) && ok) (fixedProviderViewDecision left right rest cells)
