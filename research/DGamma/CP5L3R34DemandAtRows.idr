module DGamma.CP5L3R34DemandAtRows

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirthDemand
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exhaust a stamped query on the observed three-row roster. At either
||| source the roots cannot be generated demands; the only branch uses 2@5.
public export
0 l3r34DemandAtRows :
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {left : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search) opsL endL} ->
  {right : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search) opsR endR} ->
  {discarded : List (RegistrationGeneration Nat)} ->
  (0 root0 : map fiberParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} 0 (registry endL)) = Just Root) ->
  (0 root4 : map fiberParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} 4 (registry endL)) = Just Root) ->
  (0 paired : L3R18MatchedResidentBirth protocol left right
    [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)]
    [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)] 2 2 5) ->
  L3R18ResidentBirthDemand protocol left right
    [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)]
    [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)] discarded id
l3r34DemandAtRows {protocol} {left} {right} {discarded} root0 root4 paired = query
  where
    rows : GenerationEnvironment Nat
    rows = [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)]

    0 contradictRoot : {observed : Maybe (Fiber Nat Void (const Unit) Unit Void)} ->
      {fiber : Fiber Nat Void (const Unit) Unit Void} -> {parent : Nat} ->
      (0 root : map fiberParent observed = Just Root) ->
      (0 looked : observed = Just fiber) -> (0 generated : fiberParent fiber = ChildOf parent) -> Void
    contradictRoot root looked generated = case trans (sym root)
      (trans (cong (map fiberParent) looked) (cong Just generated)) of Refl impossible

    0 query : L3R18ResidentBirthDemand protocol left right rows rows discarded id
    query 0 _ _ _ _ looked generated _ = void (contradictRoot root0 looked generated)
    query 1 _ _ _ Refl _ _ _ impossible
    query 2 _ _ _ Refl _ _ _ = paired
    query 3 _ _ _ Refl _ _ _ impossible
    query 4 _ _ _ _ looked generated _ = void (contradictRoot root4 looked generated)
    query (S (S (S (S (S _))))) _ _ _ Refl _ _ _ impossible
