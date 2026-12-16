module DGamma.L2R106SlotFreeIteration

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RestrictedIteration
import DGamma.L2R106FoundFive
import DGamma.L2R106NoRawFive
import DGamma.L2R106UnslottedInput
import DGamma.L2R106RequestAt
import DGamma.L2R106WithoutSlot

%default total
%unbound_implicits off

||| Source-selected restricted itinerary. Absence is an unchanged-input
||| branch, not an R103 trial whose refusal would have to be fabricated.
public export
data SlotFreeIteration : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  (0 source, reached : UnslottedInput initialName initialKey initial) -> (0 successes : Nat) -> Type where
  InitialFiveAbsent : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
    {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
    {0 source : UnslottedInput initialName initialKey initial} ->
    (0 absent : NoRawFive (checkedTape source)) -> SlotFreeIteration ne ke source source 0
  IteratedFromFive : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
    {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
    {0 source : UnslottedInput initialName initialKey initial} -> {0 successes : Nat} ->
    (j : Nat) -> (0 anchor : FoundFive (checkedTape source) j) ->
    (terminal : DiscoveryInput initialName initialKey initial) ->
    (itinerary : RestrictedIteration ne ke (requestAt source (j + 5)) terminal successes) ->
    SlotFreeIteration ne ke source (withoutSlot terminal) successes
