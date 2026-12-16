module DGamma.CP5L3R52ResolveEntryReadback

import DGamma.Calculus
import DGamma.CP5L3R52CapabilityEntry
import DGamma.CP5L3R52ViewProviderAt
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A vector read from the genuine evaluator exposes each native successful
||| dependent lookup, not just its provider name.
public export
0 l3r52ResolveEntryReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) ->
  (state : SystemState name key value world error) -> (view : View name deps) ->
  (values : DepValues key value deps) ->
  resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    deps view (registry state) = Just values ->
  (wanted : key) -> (position : Elem wanted deps) ->
  providerValueAt @{nameEq} @{keyEq} (l3r52ViewProviderAt view position) wanted state = Just (l3r52CapabilityEntry values position)
l3r52ResolveEntryReadback {name} {key} {world} {error} {value} nameEq keyEq (k :: keys) state
    (ProviderView provider tailView) (OneDepValue first tailValues) resolved wanted position =
  case peelHead (providerValueAt @{nameEq} @{keyEq} provider k state) Refl of
    (headHit, tailHit) => case position of
      Here => headHit
      There later => l3r52ResolveEntryReadback nameEq keyEq keys state tailView tailValues tailHit wanted later
  where
    0 peelTail : (actual : value k) -> providerValueAt @{nameEq} @{keyEq} provider k state = Just actual ->
      (observed : Maybe (DepValues key value keys)) ->
      resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        keys tailView (registry state) = observed ->
      map (OneDepValue actual) observed = Just (OneDepValue first tailValues) ->
      ( providerValueAt @{nameEq} @{keyEq} provider k state = Just first,
        resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
          keys tailView (registry state) = Just tailValues )
    peelTail actual headExact Nothing tailExact hit = case hit of Refl impossible
    peelTail actual headExact (Just actualTail) tailExact hit =
      case hit of Refl => (headExact, tailExact)

    0 peelHead : (observed : Maybe (value k)) -> providerValueAt @{nameEq} @{keyEq} provider k state = observed ->
      ( providerValueAt @{nameEq} @{keyEq} provider k state = Just first,
        resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
          keys tailView (registry state) = Just tailValues )
    peelHead Nothing exact = case trans (sym none) resolved of Refl impossible
      where
        0 none : resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
          (k :: keys) (ProviderView provider tailView) (registry state) = Nothing
        none = rewrite exact in Refl
    peelHead (Just actual) exact = peelTail actual exact
      (resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error} keys tailView (registry state)) Refl
      (trans (sym some) resolved)
      where
        0 some : resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
          (k :: keys) (ProviderView provider tailView) (registry state) =
          map (OneDepValue actual)
            (resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error} keys tailView (registry state))
        some = rewrite exact in Refl
