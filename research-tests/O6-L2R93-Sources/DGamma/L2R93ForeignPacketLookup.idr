module DGamma.L2R93ForeignPacketLookup

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R76ResidentDecisionFrame
import DGamma.L2R85CheckedForeignLookup

%default total
%unbound_implicits off

||| Only the lookup agrees pointwise on Nat. The checked operation stays
||| under its own dictionaries, including its original key decisions.
export
0 foreignPacketLookup : (ne, obs : DecEq Nat) -> (ke : DecEq Bool) ->
  (op : Action Nat Bool (\_ => Unit) Unit String) -> (tag : RuleTag) ->
  (a, b : SystemState Nat Bool (\_ => Unit) Unit String) -> (row : Fiber Nat Bool (\_ => Unit) Unit String) ->
  (0 foreign : Not (the Nat 5 = actionOwner op)) ->
  (0 actual : checkedApplyAction @{ne} @{ke} op a = Just (tag, b)) ->
  lookupFiber @{obs} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 5 (registry b) =
  lookupFiber @{obs} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} 5 (registry a)
foreignPacketLookup ne obs ke op tag a b row foreign actual =
  trans (residentDecisionFrame obs ne 5 row b)
    (trans (checkedForeignLookup ne ke 5 op tag a b foreign actual) (residentDecisionFrame ne obs 5 row a))
