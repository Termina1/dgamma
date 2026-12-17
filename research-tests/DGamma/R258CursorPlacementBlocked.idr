module DGamma.R258CursorPlacementBlocked

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R258RootCursorPair
import Decidable.Equality

%default total
%unbound_implicits off

||| Specialize a refusal on the precisely indexed second tape to the
||| producer's actual reached cursor. Never transfer placement using only
||| an endpoint relation or a matching external word.
public export
0 r258CursorPlacementBlocked :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, afterFirst, afterSecond, referenceEnd : SystemState name key value world error} ->
  {source : Transitions initial final} -> {firstTape : Transitions initial afterFirst} ->
  {secondTape : Transitions initial afterSecond} -> {reference : Transitions initial referenceEnd} ->
  {root : name} -> {component : Component key value world error} -> {cut : Nat} ->
  {support : SystemState name key value world error} -> {order : List name} ->
  (pair : R258RootCursorPair name key world error value protocol nameEq keyEq source firstTape secondTape root component cut) ->
  Not (CanonicalInputPlacement name key world error value nameEq keyEq support order reference secondTape) ->
  Not (CanonicalInputPlacement name key world error value nameEq keyEq support order reference
    (cursorTrace (rootCursor (afterFinish pair))))
r258CursorPlacementBlocked {name} {key} {world} {error} {value} {nameEq} {keyEq} {initial} {reference} {support} {order}
    pair blocked claimed = blocked (replace {p = placementAt} (secondTapeExact pair) claimed)
  where
    0 placementAt : (end : SystemState name key value world error ** Transitions initial end) -> Type
    placementAt target = CanonicalInputPlacement name key world error value nameEq keyEq support order reference (DPair.snd target)
