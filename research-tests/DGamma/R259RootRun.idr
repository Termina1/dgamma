module DGamma.R259RootRun

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258RootCursor
import DGamma.R259StepRefusal
import DGamma.R259StepAdvance
import DGamma.R259StepCursor
import Decidable.Equality

%default total
%unbound_implicits off

||| The fuel bound is a requested number of crossings, not a purported
||| neighboring lifecycle length. Stops retain every prior actual advance.
public export
data R259RootRun : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  Nat -> R258RootCursor name key world error value protocol nameEq keyEq source root component origin position -> Type where
  R259RunDone : {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
    {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    R259RootRun Z packet
  R259RunRefused : {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
    {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    {fuel : Nat} -> (refusal : R259StepRefusal packet) ->
    (0 observed : r259StepCursor protocol nameEq keyEq root component packet = Left refusal) -> R259RootRun (S fuel) packet
  R259RunAdvanced : {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
    {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    {fuel : Nat} -> (step : R259StepAdvance packet) ->
    (0 observed : r259StepCursor protocol nameEq keyEq root component packet = Right step) ->
    R259RootRun fuel (nextRoot step) -> R259RootRun (S fuel) packet
