module DGamma.L2R76NatRegistryDecisionCoherence

import Builtin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Each lawful Nat decision agrees on presence at this head. Only the
||| observable operations agree; no equality of dictionaries is asserted.
export
0 natRegistryDecisionCoherence : {a : Type} -> (l, r : DecEq Nat) -> (wanted : Nat) -> (next : a) ->
  (entries : List (Binding Nat (\_ => a))) ->
  (lookupEntries @{l} wanted entries = lookupEntries @{r} wanted entries,
   deleteEntries @{l} wanted entries = deleteEntries @{r} wanted entries,
   replaceEntries @{l} wanted next entries = replaceEntries @{r} wanted next entries)
natRegistryDecisionCoherence l r wanted next [] = (Refl, Refl, Refl)
natRegistryDecisionCoherence {a} l r wanted next (Bind found old :: tail) =
  decide found (decEq @{l} wanted found) (decEq @{r} wanted found) Refl Refl
  where
    0 decide : (atHead : Nat) -> (ld, rd : Dec (wanted = atHead)) ->
      (0 le : decEq @{l} wanted atHead = ld) -> (0 re : decEq @{r} wanted atHead = rd) ->
      (lookupEntries {value = \_ => a} @{l} wanted (Bind atHead old :: tail) = lookupEntries @{r} wanted (Bind atHead old :: tail),
       deleteEntries {value = \_ => a} @{l} wanted (Bind atHead old :: tail) = deleteEntries @{r} wanted (Bind atHead old :: tail),
       replaceEntries {value = \_ => a} @{l} wanted next (Bind atHead old :: tail) = replaceEntries @{r} wanted next (Bind atHead old :: tail))
    decide _ (Yes Refl) (Yes Refl) le re = rewrite le in rewrite re in (Refl, Refl, Refl)
    decide _ (Yes same) (No diff) _ _ = void (diff same)
    decide _ (No diff) (Yes same) _ _ = void (diff same)
    decide atHead (No _) (No _) le re = rewrite le in rewrite re in
      case natRegistryDecisionCoherence l r wanted next tail of
        (see, removed, change) => (see, cong (Bind atHead old ::) removed, cong (Bind atHead old ::) change)
