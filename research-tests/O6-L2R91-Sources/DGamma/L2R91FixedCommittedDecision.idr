module DGamma.L2R91FixedCommittedDecision

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R91FixedProviderValueDecision

%default total
%unbound_implicits off

||| Walk the actual committed view over its unchanged target registry.
||| The recursive check observes the same provider availability and value.
export
0 fixedCommittedDecision : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nl, nr : DecEq name) -> (kl, kr : DecEq key) -> (deps : List key) -> (view : View name deps) ->
  (cells : Registry name key value world error) ->
  resolveCommittedValues @{nl} @{kl} {world} {error} {value} deps view cells =
  resolveCommittedValues @{nr} @{kr} {world} {error} {value} deps view cells
fixedCommittedDecision nl nr kl kr [] EmptyView cells = Refl
fixedCommittedDecision {name} {key} {world} {error} {value} nl nr kl kr (k :: ks) (ProviderView provider rest) cells =
  consume (valueFromProvider @{nr} @{kr} {name} {key} {world} {error} {value} provider k cells)
    (fixedProviderValueDecision nl nr kl kr provider k cells) Refl
  where
    0 consume : (seen : Maybe (value k)) ->
      (0 readL : valueFromProvider @{nl} @{kl} {name} {key} {world} {error} {value} provider k cells = seen) ->
      (0 readR : valueFromProvider @{nr} @{kr} {name} {key} {world} {error} {value} provider k cells = seen) ->
      resolveCommittedValues @{nl} @{kl} {world} {error} {value} (k :: ks) (ProviderView provider rest) cells =
      resolveCommittedValues @{nr} @{kr} {world} {error} {value} (k :: ks) (ProviderView provider rest) cells
    consume Nothing readL readR = rewrite readL in rewrite readR in Refl
    consume (Just v) readL readR = rewrite readL in rewrite readR in
      cong (map (OneDepValue v)) (fixedCommittedDecision nl nr kl kr ks rest cells)
