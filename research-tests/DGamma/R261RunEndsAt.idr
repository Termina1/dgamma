module DGamma.R261RunEndsAt

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R259StepAdvance
import DGamma.R259StepCursor
import DGamma.R259StepRefusal
import Decidable.Equality

%default total
%unbound_implicits off

||| Relate an actual run to the cursor in its Done branch. The relation
||| cannot shorten the run, invent an output tape, or absorb a refusal.
public export
data R261RunEndsAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel, reachedAt : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  R259RootRun fuel packet ->
  R258RootCursor name key world error value protocol nameEq keyEq source root component origin reachedAt -> Type where
  R261EndsDone : {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
    {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    R261RunEndsAt (R259RunDone {packet}) packet
  R261EndsAdvanced : {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root : name} -> {component : Component key value world error} -> {origin, position, fuel, reachedAt : Nat} ->
    {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    {reached : R258RootCursor name key world error value protocol nameEq keyEq source root component origin reachedAt} ->
    (step : R259StepAdvance packet) ->
    (0 observed : r259StepCursor protocol nameEq keyEq root component packet = Right step) ->
    {suffix : R259RootRun fuel (nextRoot step)} -> R261RunEndsAt suffix reached ->
    R261RunEndsAt (R259RunAdvanced step observed suffix) reached
