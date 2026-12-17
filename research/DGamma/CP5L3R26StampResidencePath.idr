module DGamma.CP5L3R26StampResidencePath

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Every source and the final cut of this exact generation scan read the
||| same stamp and a literal cell. There is no constructor that skips a
||| removal and reinstalls the witness at a later birth of the raw key.
public export
data L3R26StampResidencePath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> (child : name) -> RegistrationGeneration name ->
  {first, end : SystemState name key value world error} ->
  {site, last : Nat} -> {live, finalLive : GenerationEnvironment name} ->
  {tape : Transitions first end} ->
  (0 scanned : GenerationTraceScan nameEq site live tape last finalLive) -> Type where
  L3R26ResidentEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {child : name} -> {stamp : RegistrationGeneration name} ->
    {state : SystemState name key value world error} ->
    {site : Nat} -> {live : GenerationEnvironment name} ->
    (cell : Fiber name key value world error) ->
    (0 stampFound : lookupCurrentGeneration @{nameEq} child live = Just stamp) ->
    (0 cellFound : lookupFiber @{nameEq} child (registry state) = Just cell) ->
    L3R26StampResidencePath child stamp
      (the (GenerationTraceScan nameEq site live (the (Transitions state state) NoTransitions) site live)
        GenerationTraceScanEnd)
  L3R26ResidentStep :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {child : name} -> {stamp : RegistrationGeneration name} ->
    {first, middle, end : SystemState name key value world error} ->
    {site, last : Nat} -> {live, finalLive : GenerationEnvironment name} ->
    (edge : Transition first middle) -> (rest : Transitions middle end) ->
    {0 next : GenerationTraceScan nameEq (S site)
      (advanceGenerationEnvironment @{nameEq} site (transitionAction edge) live) rest last finalLive} ->
    (cell : Fiber name key value world error) ->
    (0 stampFound : lookupCurrentGeneration @{nameEq} child live = Just stamp) ->
    (0 cellFound : lookupFiber @{nameEq} child (registry first) = Just cell) ->
    L3R26StampResidencePath {nameEq} child stamp {site = S site}
      {live = advanceGenerationEnvironment @{nameEq} site (transitionAction edge) live} next ->
    L3R26StampResidencePath {nameEq} child stamp {site} {live}
      (GenerationTraceScanStep {ordinal = site} {live = live} edge rest next)
