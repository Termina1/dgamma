module DGamma.R271ControlAtHead

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R246ControlBirthReadback
import DGamma.R267ControlPhases
import DGamma.R271HeadAtSlot

%default total
%unbound_implicits off

||| Use the target row at the very same physical cut as the native head.
||| The source row and source control phase are not constructor inputs.
public export
0 r271ControlAtHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, start, next, end, final : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial final} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  (front : Transitions initial start) -> (edge : Transition start next) -> (rest : Transitions next end) ->
  (outside : Transitions end final) ->
  appendTransitions front (appendTransitions (MoreTransitions edge rest) outside) = target ->
  {root : name} -> {action : Action name key value world error} -> {control : O19LocalControl root action} ->
  {hit : LocatedActionOccurrence action target} -> (phase : R267ControlPhases chain control hit) ->
  locatedActionOrdinal hit = transitionCount front ->
  lookupFiber @{nameEq} root (registry start) = Just (controlNewRow (controlRowsAtCuts phase))
r271ControlAtHead {nameEq} front edge rest outside split {root} {hit} phase slot =
  replace {p = \state => lookupFiber @{nameEq} root (registry state) = Just (controlNewRow (controlRowsAtCuts phase))}
    (r271HeadAtSlot front edge rest outside split hit slot) (controlNewFound (controlRowsAtCuts phase))
