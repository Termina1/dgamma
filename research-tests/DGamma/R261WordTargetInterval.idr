module DGamma.R261WordTargetInterval

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259PhysicalWord
import DGamma.R259RootRun
import DGamma.R259StepAdvance
import DGamma.R259StepCursor
import DGamma.R259StepRefusal
import DGamma.R259WordRun
import DGamma.R261MovedRightSite
import DGamma.R261RetainEarlierSite
import DGamma.R261RunEndsAt
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Fold the successful word witness of the actual interpreter. The head
||| moves to k on its node, stays there through all later sealed prefixes,
||| and the recursive interval starts at S k on that same final tape.
public export
0 r261WordTargetInterval : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {word : List (Action name key value world error, RuleTag)} -> {run : R259RootRun fuel packet} ->
  R259WordRun word run ->
  (reachedAt : Nat ** (reached : R258RootCursor name key world error value protocol nameEq keyEq source root component origin reachedAt **
    (reachedAt = position + length word, R261RunEndsAt run reached,
     R259PhysicalWord (cursorTrace (rootCursor reached)) position word)))
r261WordTargetInterval {position} {packet} R259WordRunNil =
  (position ** (packet ** (sym (plusZeroRightNeutral position), R261EndsDone, R259PhysicalNil)))
r261WordTargetInterval {position} {packet} (R259WordRunCons {request} {tag} {rest} step observed _ action rule later) =
  case r261WordTargetInterval later of
    (reachedAt ** (reached ** (width, ends, sites))) =>
      (reachedAt ** (reached ** (trans width (plusSuccRightSucc position (length rest)),
        R261EndsAdvanced step observed ends,
        R259PhysicalCons
          (replace {p = \nativeTag => R239MeasuredSite request nativeTag position (cursorTrace (rootCursor reached))} rule
            (replace {p = \label => R239MeasuredSite label (transitionTag (headEdge step)) position (cursorTrace (rootCursor reached))}
              action (r261RetainEarlierSite ends reflexive (r261MovedRightSite packet step)))) sites)))
