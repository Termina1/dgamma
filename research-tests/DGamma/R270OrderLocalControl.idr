module DGamma.R270OrderLocalControl

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R267ControlLink
import DGamma.R267ControlPhases
import DGamma.R269LocalHit
import DGamma.R270ControlInWindow

%default total
%unbound_implicits off

||| The source and target scanner equations stay in the R267 link. Only
||| the target chronological inequality is restricted to this window.
public export
0 r270OrderLocalControl : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  (front : Transitions initial start) -> (segment : Transitions start end) ->
  {root : name} -> {action : Action name key value world error} -> {control : O19LocalControl root action} ->
  {hit : LocatedActionOccurrence action target} -> {phase : R267ControlPhases chain control hit} ->
  {component : Component key value world error} -> {birth : LocatedActionOccurrence (OInsert root Root component) target} ->
  R267ControlLink phase birth -> R269LocalHit front segment birth -> R269LocalHit front segment hit ->
  R270ControlInWindow front segment phase birth
r270OrderLocalControl front segment link born controlled = MkR270ControlInWindow link born controlled
  (cancel (transitionCount front)
    (replace {p = LT (transitionCount front + locatedActionOrdinal (localHit born))} (localPosition controlled)
      (replace {p = \slot => LT slot (locatedActionOrdinal hit)} (localPosition born) (returnedBirthBeforeControl link))))
  where
    0 cancel : (width : Nat) -> {left, right : Nat} -> LT (width + left) (width + right) -> LT left right
    cancel Z ordered = ordered
    cancel (S width) (LTESucc ordered) = cancel width ordered
