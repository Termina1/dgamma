module DGamma.L2R105ObservedTrial

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R103PhysicalDiscoveryResult
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RejectedDiscovery
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105TrialSuccess

%default total
%unbound_implicits off

||| Observation of one execution, sealed with the equation for the same
||| input (including trail and both pairs of dictionaries).
public export
data ObservedTrial : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  DiscoveryInput initialName initialKey initial -> Type where
  TrialStopped : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
    {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
    {0 request : DiscoveryInput initialName initialKey initial} ->
    (answer : PhysicalDiscoveryResult ne ke (inputTape request) (inputSlot request)) ->
    (0 rejected : RejectedDiscovery answer) -> (0 literal : runInput ne ke request = answer) ->
    ObservedTrial ne ke request
  TrialSucceeded : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
    {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
    {0 request : DiscoveryInput initialName initialKey initial} ->
    (success : TrialSuccess ne ke (inputTape request) (inputSlot request)) ->
    (0 literal : runInput ne ke request = successAsResult (inputTape request) success) ->
    ObservedTrial ne ke request
