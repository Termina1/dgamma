module DGamma.L2R89ScreenedInsertRefusal

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R10OrdinalData

%default total
%unbound_implicits off

||| Distinct native failures after a positive compatibility screen.
||| Occupancy reports the actual row; a checked-evaluator refusal keeps
||| the successful absence test, without inventing a rejection reason.
public export
data ScreenedInsertRefusal : (root : Nat) -> Component Bool (\_ => Unit) Unit String ->
  SystemState Nat Bool (\_ => Unit) Unit String -> Type where
  ScreenedRootOccupied : {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
    {before : SystemState Nat Bool (\_ => Unit) Unit String} ->
    (row : Fiber Nat Bool (\_ => Unit) Unit String) ->
    (0 found : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{fst fixtureDictionaries} root (registry before) = Just row) ->
    ScreenedInsertRefusal root comp before
  ScreenedRootRuleRejected : {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
    {before : SystemState Nat Bool (\_ => Unit) Unit String} ->
    (0 absent : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{fst fixtureDictionaries} root (registry before) = Nothing) ->
    (0 rejected : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (OInsert root Root comp) before = Nothing) -> ScreenedInsertRefusal root comp before
