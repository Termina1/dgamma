module DGamma.CP5L3R33BirthDemandAtRows

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R32BirthLengthAt
import DGamma.CP5L3R32BirthLengthDemand
import DGamma.CP5L3R32LocatedGeneratedBirth
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exhaust the actual three-key scan shape. A generated demand cannot be
||| Root0 or Root4. Child2 has its own located stamp on both originals.
public export
0 l3r33BirthDemandAtRows :
  {first, end, peerFirst, peerEnd : SystemState Nat Void (const Unit) Unit Void} ->
  {source : Transitions first end} -> {peer : Transitions peerFirst peerEnd} ->
  {discarded : List (RegistrationGeneration Nat)} ->
  (sourceBorn : L3R32LocatedGeneratedBirth Nat Void Unit Void (const Unit) source 2 (MkRegistrationGeneration 2 5)) ->
  (peerBorn : L3R32LocatedGeneratedBirth Nat Void Unit Void (const Unit) peer 2 (MkRegistrationGeneration 2 5)) ->
  (0 same : birthComponent sourceBorn = birthComponent peerBorn) ->
  (0 root0 : map fiberParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} 0 (registry end)) = Just Root) ->
  (0 root4 : map fiberParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} 4 (registry end)) = Just Root) ->
  L3R32BirthLengthDemand (the (DecEq Nat) %search) (the (DecEq Void) %search) source peer
    [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)]
    [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)] discarded id
l3r33BirthDemandAtRows sourceBorn peerBorn same root0 root4 = query
  where
    rows : GenerationEnvironment Nat
    rows = [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)]

    0 contradictRoot : {observed : Maybe (Fiber Nat Void (const Unit) Unit Void)} ->
      {fiber : Fiber Nat Void (const Unit) Unit Void} -> {parent : Nat} ->
      map fiberParent observed = Just Root -> observed = Just fiber -> fiberParent fiber = ChildOf parent -> Void
    contradictRoot root exact generated = case trans (sym root)
      (trans (cong (map fiberParent) exact) (cong Just generated)) of Refl impossible

    0 query : L3R32BirthLengthDemand (the (DecEq Nat) %search) (the (DecEq Void) %search) source peer rows rows discarded id
    query 0 _ _ _ exact _ generated _ = void (contradictRoot root0 exact generated)
    query 1 _ Refl _ _ _ _ _ impossible
    query 2 _ Refl _ _ _ _ _ = MkL3R32BirthLengthAt sourceBorn (MkRegistrationGeneration 2 5) Refl peerBorn
      (cong (\c => length (componentProgram c)) same)
    query 3 _ Refl _ _ _ _ _ impossible
    query 4 _ _ _ exact _ generated _ = void (contradictRoot root4 exact generated)
    query (S (S (S (S (S _))))) _ Refl _ _ _ _ _ impossible
