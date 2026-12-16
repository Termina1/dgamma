module DGamma.L2R112SlotFreeRun

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R112NativeInput
import DGamma.L2R112PayloadRun

%default total
%unbound_implicits off

||| Absent means unchanged input and no trial. Otherwise retain all actual
||| successful trials, the precise first refusal, and the initial bound.
public export
data SlotFreeRun : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {0 initial : SystemState name key value world error} ->
  (0 ne : DecEq name) -> (0 ke : DecEq key) -> (0 owner, child : name) ->
  (0 source, terminal : NativeInput initialName initialKey initial) -> (0 successes : Nat) -> Type where
  NoRawChild : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
    {0 initial : SystemState name key value world error} -> {0 input : NativeInput initialName initialKey initial} ->
    (0 absent : (parent : Parent name) -> (payload : Component key value world error) ->
      LocatedActionOccurrence (OInsert child parent payload) (tape input) -> Void) ->
    SlotFreeRun ne ke owner child input input Z
  FromRawChild : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
    {0 initial : SystemState name key value world error} -> {0 source, terminal : NativeInput initialName initialKey initial} ->
    {0 successes : Nat} -> (j, endChild : Nat) ->
    PayloadRun ne ke owner child source j terminal endChild successes ->
    (0 within : LTE successes (transitionCount (tape source) `minus` (j + 5))) ->
    SlotFreeRun ne ke owner child source terminal successes
