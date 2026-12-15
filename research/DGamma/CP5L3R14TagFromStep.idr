module DGamma.CP5L3R14TagFromStep

import DGamma.Calculus
import DGamma.Coeffects
import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| Membership projects without equality of source callbacks.
public export
0 l3r14TagFromStep :
  {world, error : Type} -> {value : Void -> Type} ->
  {needs : List Void} -> {provides : CoeffectSpec Void} ->
  {step : StepEffect Void value world error needs provides} ->
  {program : List (StepEffect Void value world error needs provides)} ->
  Elem step program -> Elem (registrationYieldTag step) (map registrationYieldTag program)
l3r14TagFromStep Here = Here
l3r14TagFromStep (There later) = There (l3r14TagFromStep later)
