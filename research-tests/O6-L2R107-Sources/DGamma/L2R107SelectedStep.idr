module DGamma.L2R107SelectedStep

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R103PhysicalDiscoveryResult
import DGamma.L2R105AdvanceInput
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105TrialSuccess
import DGamma.L2R106RequestAt
import DGamma.L2R106UnslottedInput
import DGamma.L2R106WithoutSlot

%default total
%unbound_implicits off

||| Try any supplied physical ordinal on this exact input, not any legal
||| packet placement. The successor is precisely R105's advanced input
||| with the request ordinal projected away.
public export
data SelectedStep : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  (0 source : UnslottedInput initialName initialKey initial) -> (0 ordinal : Nat) ->
  (0 reached : UnslottedInput initialName initialKey initial) -> Type where
  LiteralStep : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
    {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
    {0 source : UnslottedInput initialName initialKey initial} -> {0 ordinal : Nat} ->
    (success : TrialSuccess ne ke (checkedTape source) ordinal) ->
    (0 literal : runInput ne ke (requestAt source ordinal) = successAsResult (checkedTape source) success) ->
    SelectedStep ne ke source ordinal (withoutSlot (advanceInput (requestAt source ordinal) success))
