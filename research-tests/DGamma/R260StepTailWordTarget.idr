module DGamma.R260StepTailWordTarget

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259PhysicalWord
import DGamma.R259StepAdvance
import DGamma.R260StepTailTarget
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| All remaining nominated sites are re-read on the next seal, at their
||| unchanged absolute indices beyond the transposed pair.
public export
0 r260StepTailWordTarget : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (step : R259StepAdvance old) -> {at : Nat} -> {word : List (Action name key value world error, RuleTag)} ->
  LTE (S (S position)) at -> R259PhysicalWord (cursorTrace (rootCursor old)) at word ->
  R259PhysicalWord (cursorTrace (rootCursor (nextRoot step))) at word
r260StepTailWordTarget old step past R259PhysicalNil = R259PhysicalNil
r260StepTailWordTarget old step past (R259PhysicalCons head rest) =
  R259PhysicalCons (r260StepTailTarget old step past head) (r260StepTailWordTarget old step (grow past) rest)
  where
    0 grow : {a, b : Nat} -> LTE a b -> LTE a (S b)
    grow LTEZero = LTEZero
    grow (LTESucc earlier) = LTESucc (grow earlier)
