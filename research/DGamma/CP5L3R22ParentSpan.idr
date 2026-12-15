module DGamma.CP5L3R22ParentSpan

import DGamma.Calculus
import DGamma.CP5L3R22ParentBoundary

%default total
%unbound_implicits off

||| All physical edges between two cuts on ONE native tape. Each scanned
||| edge in the gap excludes a boundary of the selected parent. The initial
||| cut is immediately after its Begin; the terminal cut is before the birth.
public export
data L3R22ParentSpan :
  {name, key, world, error : Type} -> {value : key -> Type} -> (parent : name) ->
  {opened, current, finalState : SystemState name key value world error} ->
  Transitions opened finalState -> Transitions current finalState -> Type where
  L3R22SpanEmpty :
    {name, key, world, error : Type} -> {value : key -> Type} -> {parent : name} ->
    {opened, finalState : SystemState name key value world error} ->
    (rest : Transitions opened finalState) -> L3R22ParentSpan parent rest rest
  L3R22SpanExtend :
    {name, key, world, error : Type} -> {value : key -> Type} -> {parent : name} ->
    {opened, current, middle, finalState : SystemState name key value world error} ->
    {fromOpening : Transitions opened finalState} ->
    (edge : Transition current middle) -> (rest : Transitions middle finalState) ->
    (0 clear : Not (L3R22ParentBoundary parent (transitionAction edge))) ->
    L3R22ParentSpan parent fromOpening (MoreTransitions edge rest) ->
    L3R22ParentSpan parent fromOpening rest
