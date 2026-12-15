module DGamma.R259WordRunStartingInterval

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259StepAdvance
import DGamma.R259RootRun
import DGamma.R259WordRun
import DGamma.R259StepHeadSite
import DGamma.R259StepTailWordOrigin
import DGamma.R259PhysicalWord
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| All successive observed heads really came from the single contiguous
||| region immediately after the starting root. Only seals, not name/tag
||| lookup, identify their initial physical positions.
public export
0 r259WordRunStartingInterval : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {word : List (Action name key value world error, RuleTag)} -> {run : R259RootRun fuel packet} ->
  R259WordRun word run -> R259PhysicalWord (cursorTrace (rootCursor packet)) (S position) word
r259WordRunStartingInterval R259WordRunNil = R259PhysicalNil
r259WordRunStartingInterval {position} {packet} (R259WordRunCons {request} step _ _ action tag later) =
  R259PhysicalCons
    (replace {p = \rule => R239MeasuredSite request rule (S position) (cursorTrace (rootCursor packet))} tag
      (replace {p = \label => R239MeasuredSite label (transitionTag (headEdge step)) (S position) (cursorTrace (rootCursor packet))}
        action (r259StepHeadSite packet step)))
    (r259StepTailWordOrigin packet step (self (S (S position))) (r259WordRunStartingInterval later))
  where
    0 self : (n : Nat) -> LTE n n
    self Z = LTEZero
    self (S n) = LTESucc (self n)
