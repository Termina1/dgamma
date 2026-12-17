module DGamma.R271LocalEarlier

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R269LocalHit

%default total
%unbound_implicits off

||| Strict physical order of any two localized hits survives subtraction
||| of their common window front. Neither hit need be a control.
public export
0 r271LocalEarlier : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, start, end, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (front : Transitions initial start) -> {segment : Transitions start end} ->
  {left, right : Action name key value world error} ->
  {earlier : LocatedActionOccurrence left tape} -> {later : LocatedActionOccurrence right tape} ->
  (first : R269LocalHit front segment earlier) -> (second : R269LocalHit front segment later) ->
  LT (locatedActionOrdinal earlier) (locatedActionOrdinal later) ->
  LT (locatedActionOrdinal (localHit first)) (locatedActionOrdinal (localHit second))
r271LocalEarlier front first second order = cancel (transitionCount front)
  (replace {p = LT (transitionCount front + locatedActionOrdinal (localHit first))} (localPosition second)
    (replace {p = \slot => LT slot (locatedActionOrdinal later)} (localPosition first) order))
  where
    0 cancel : (width : Nat) -> {small, large : Nat} -> LT (width + small) (width + large) -> LT small large
    cancel Z lt = lt
    cancel (S width) (LTESucc lt) = cancel width lt
