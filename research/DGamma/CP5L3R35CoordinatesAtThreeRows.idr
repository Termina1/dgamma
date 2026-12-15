module DGamma.CP5L3R35CoordinatesAtThreeRows

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R35GeneratedCoordinates
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exhaust the literal stamp roster using actual observations of its two
||| roots. No birth or matching information is consulted for any query.
public export
0 l3r35CoordinatesAtThreeRows : {end : SystemState Nat Void (const Unit) Unit Void} ->
  (0 root0 : map fiberParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} 0 (registry end)) = Just Root) ->
  (0 root4 : map fiberParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} 4 (registry end)) = Just Root) ->
  L3R35GeneratedCoordinates {end} (the (DecEq Nat) %search)
    [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)] 2 5
l3r35CoordinatesAtThreeRows root0 root4 = query
  where
    0 notGenerated : {observed : Maybe (Fiber Nat Void (const Unit) Unit Void)} ->
      {cell : Fiber Nat Void (const Unit) Unit Void} -> {parent : Nat} ->
      (0 root : map fiberParent observed = Just Root) -> (0 present : observed = Just cell) ->
      (0 child : fiberParent cell = ChildOf parent) -> Void
    notGenerated root present child = case trans (sym root)
      (trans (cong (map fiberParent) present) (cong Just child)) of Refl impossible

    0 query : L3R35GeneratedCoordinates {end} (the (DecEq Nat) %search)
      [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)] 2 5
    query 0 _ _ _ _ present child = void (notGenerated root0 present child)
    query 1 _ _ _ Refl _ _ impossible
    query 2 _ _ _ Refl _ _ = Refl
    query 3 _ _ _ Refl _ _ impossible
    query 4 _ _ _ _ present child = void (notGenerated root4 present child)
    query (S (S (S (S (S _))))) _ _ _ Refl _ _ impossible
