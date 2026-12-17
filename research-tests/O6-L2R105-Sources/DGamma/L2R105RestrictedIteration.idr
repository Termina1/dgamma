module DGamma.L2R105RestrictedIteration

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R103PhysicalDiscoveryResult
import DGamma.L2R105AdvanceInput
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RejectedDiscovery
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105TrialSuccess

%default total
%unbound_implicits off

||| One certified itinerary. The ending index is the input of the real
||| first non-success, not an expected tape or a fuel-exhaustion marker.
||| Every step binds the exact R103 result before taking its successor.
public export
data RestrictedIteration : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  (0 request, terminal : DiscoveryInput initialName initialKey initial) -> (0 successes : Nat) -> Type where
  IterationStopped : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
    {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
    {0 request : DiscoveryInput initialName initialKey initial} ->
    (answer : PhysicalDiscoveryResult ne ke (inputTape request) (inputSlot request)) ->
    (0 rejected : RejectedDiscovery answer) -> (0 literal : runInput ne ke request = answer) ->
    RestrictedIteration ne ke request request 0
  IterationStep : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
    {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
    {0 request, terminal : DiscoveryInput initialName initialKey initial} -> {0 successes : Nat} ->
    (success : TrialSuccess ne ke (inputTape request) (inputSlot request)) ->
    (0 literal : runInput ne ke request = successAsResult (inputTape request) success) ->
    (later : RestrictedIteration ne ke (advanceInput request success) terminal successes) ->
    RestrictedIteration ne ke request terminal (S successes)
