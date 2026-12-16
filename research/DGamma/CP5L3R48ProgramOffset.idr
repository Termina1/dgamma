module DGamma.CP5L3R48ProgramOffset

%default total
%unbound_implicits off

||| Position in a literal program, distinguishing repeated equal steps.
||| The selected instruction and its precise continuation are both indices.
public export
data L3R48ProgramOffset : {a : Type} -> List a -> Nat -> a -> List a -> Type where
  L3R48OffsetHere : {a : Type} -> {step : a} -> {rest : List a} ->
    L3R48ProgramOffset (step :: rest) Z step rest
  L3R48OffsetThere : {a : Type} -> {head, step : a} -> {steps, rest : List a} -> {offset : Nat} ->
    L3R48ProgramOffset steps offset step rest -> L3R48ProgramOffset (head :: steps) (S offset) step rest
