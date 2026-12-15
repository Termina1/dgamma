module DGamma.L2R69LocatedOwnerRole

import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R23ChainWord
import DGamma.L2R32LocatedWord
import DGamma.L2R69OwnerActionRole
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| Projection preserves the physical slot of any actual located action.
export
0 locatedOwnerRole : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {run : Transitions initial final} ->
  {action : Action name key value world error} -> (occ : LocatedActionOccurrence action run) ->
  wordSlot (locatedActionOrdinal occ) (map ownerActionRole (chainWord run)) = Just (ownerActionRole action)
locatedOwnerRole {run} {action} occ = trans
  (atMap ownerActionRole (locatedActionOrdinal occ) (chainWord run))
  (cong (map ownerActionRole) (locatedWordSlot occ))
  where
    0 atMap : {a, b : Type} -> (f : a -> b) -> (slot : Nat) -> (xs : List a) ->
      wordSlot slot (map f xs) = map f (wordSlot slot xs)
    atMap f slot [] = Refl
    atMap f Z (x :: xs) = Refl
    atMap f (S slot) (x :: xs) = atMap f slot xs
