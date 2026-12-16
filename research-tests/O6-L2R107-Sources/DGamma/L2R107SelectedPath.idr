module DGamma.L2R107SelectedPath

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R106UnslottedInput
import DGamma.L2R107SelectedStep

%default total
%unbound_implicits off

||| Finite executions of exactly the one-step relation. The middle input
||| at each constructor is literally shared, including its availability.
public export
data SelectedPath : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  (0 source, reached : UnslottedInput initialName initialKey initial) -> (0 steps : Nat) -> Type where
  PathDone : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
    {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
    {0 source : UnslottedInput initialName initialKey initial} -> SelectedPath ne ke source source 0
  PathNext : {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
    {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
    {0 source, middle, reached : UnslottedInput initialName initialKey initial} -> {0 ordinal, steps : Nat} ->
    (0 first : SelectedStep ne ke source ordinal middle) -> (rest : SelectedPath ne ke middle reached steps) ->
    SelectedPath ne ke source reached (S steps)
