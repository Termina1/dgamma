module DGamma.R259WordRun

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259StepRefusal
import DGamma.R259StepAdvance
import DGamma.R259StepCursor
import DGamma.R259RootRun
import Decidable.Equality

%default total
%unbound_implicits off

||| Only successful native nodes contribute. The indexed run itself,
||| not a separate list, has every exact consumed request and rule.
public export
data R259WordRun : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  {fuel : Nat} -> {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  List (Action name key value world error, RuleTag) -> R259RootRun fuel packet -> Type where
  R259WordRunNil : {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
    {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    R259WordRun [] (R259RunDone {packet})
  R259WordRunCons : {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
    {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    {fuel : Nat} -> {request : Action name key value world error} -> {tag : RuleTag} ->
    {rest : List (Action name key value world error, RuleTag)} ->
    (step : R259StepAdvance packet) ->
    (0 observed : r259StepCursor protocol nameEq keyEq root component packet = Right step) ->
    (suffix : R259RootRun fuel (nextRoot step)) ->
    (0 exactAction : transitionAction (headEdge step) = request) -> (0 exactTag : transitionTag (headEdge step) = tag) ->
    R259WordRun rest suffix -> R259WordRun ((request, tag) :: rest) (R259RunAdvanced step observed suffix)
