module DGamma.CP5L3R52ViewLookupAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R52ViewProviderAt
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| A positional provider is the genuine keyed selection on unique deps.
public export
0 l3r52ViewLookupAt : {name, key : Type} -> {deps : List key} -> {wanted : key} ->
  (keyEq : DecEq key) -> (view : View name deps) -> UniqueKeys deps ->
  (position : Elem wanted deps) ->
  viewLookup @{keyEq} wanted deps view = Just (l3r52ViewProviderAt view position)
l3r52ViewLookupAt {wanted} keyEq (ProviderView provider tail) (UniqueCons _ _) Here =
  consume (decEq @{keyEq} wanted wanted) Refl
  where
    0 consume : (observed : Dec (wanted = wanted)) -> decEq @{keyEq} wanted wanted = observed ->
      viewLookup @{keyEq} wanted (wanted :: _) (ProviderView provider tail) = Just provider
    consume (Yes Refl) observed = rewrite observed in Refl
    consume (No different) _ = void (different Refl)
l3r52ViewLookupAt {wanted} keyEq (ProviderView {k = head} {rest = keys} provider tail) (UniqueCons fresh unique) (There later) =
  consume (decEq @{keyEq} wanted head) Refl
  where
    0 consume : (observed : Dec (wanted = head)) -> decEq @{keyEq} wanted head = observed ->
      viewLookup @{keyEq} wanted (head :: keys) (ProviderView provider tail) = Just (l3r52ViewProviderAt tail later)
    consume (Yes same) _ = void (fresh (replace {p = \k => Elem k keys} same later))
    consume (No _) observed = rewrite observed in l3r52ViewLookupAt keyEq tail unique later
