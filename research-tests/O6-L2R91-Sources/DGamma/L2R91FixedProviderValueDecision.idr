module DGamma.L2R91FixedProviderValueDecision

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R91FixedRegistryLookupDecision
import DGamma.L2R91FixedTableLookupDecision

%default total
%unbound_implicits off

||| Inspect the same provider and its same owned table; only the choice of
||| lawful name and key decisions varies.
export
0 fixedProviderValueDecision : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nl, nr : DecEq name) -> (kl, kr : DecEq key) -> (provider : name) -> (k : key) ->
  (cells : Registry name key value world error) ->
  valueFromProvider @{nl} @{kl} {name} {key} {world} {error} {value} provider k cells =
  valueFromProvider @{nr} @{kr} {name} {key} {world} {error} {value} provider k cells
fixedProviderValueDecision {name} {key} {world} {error} {value} nl nr kl kr provider k cells =
  consume (lookupFiber @{nr} {name} {key} {world} {error} {value} provider cells)
    (fixedRegistryLookupDecision nl nr provider cells) Refl
  where
    0 sameTable : (table : CoeffectContext key value) -> lookupBinding @{kl} k table = lookupBinding @{kr} k table
    sameTable (MkCoeffectContext entries _) = fixedTableLookupDecision kl kr k entries

    0 consume : (row : Maybe (Fiber name key value world error)) ->
      (0 readL : lookupFiber @{nl} {name} {key} {world} {error} {value} provider cells = row) ->
      (0 readR : lookupFiber @{nr} {name} {key} {world} {error} {value} provider cells = row) ->
      valueFromProvider @{nl} @{kl} {name} {key} {world} {error} {value} provider k cells =
      valueFromProvider @{nr} @{kr} {name} {key} {world} {error} {value} provider k cells
    consume Nothing readL readR = rewrite readL in rewrite readR in Refl
    consume (Just row) readL readR = rewrite readL in rewrite readR in sameTable (ownedValues (fiberTable row))
