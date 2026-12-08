module DGamma.CP5O19StableRootsSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19RootInputSeparationSpike
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Full external word including native source-sensitive Retire and Remove.
||| Every skipped step comes with its own exclusion on the same dictionary.
public export
data StableRootTape :
  {name, key, world, error : Type} -> {value : key -> Type} -> (nameEq : DecEq name) ->
  {first, last : SystemState name key value world error} ->
  Transitions first last -> List (Action name key value world error) -> Type where
  TapeEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {state : SystemState name key value world error} ->
    StableRootTape nameEq (NoTransitions {state}) []
  TapeInternal : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {before, middle, last : SystemState name key value world error} ->
    {word : List (Action name key value world error)} ->
    (step : Transition before middle) -> (rest : Transitions middle last) ->
    (0 excluded : Not (RootOrchestrationStep nameEq step)) -> StableRootTape nameEq rest word ->
    StableRootTape nameEq (MoreTransitions step rest) word
  TapeExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {before, middle, last : SystemState name key value world error} ->
    {word : List (Action name key value world error)} ->
    (step : Transition before middle) -> (rest : Transitions middle last) ->
    (0 root : RootOrchestrationStep nameEq step) -> StableRootTape nameEq rest word ->
    StableRootTape nameEq (MoreTransitions step rest) (transitionAction step :: word)

export
0 freeTape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> NoRootOrchestration nameEq trace -> StableRootTape nameEq trace []
freeTape NoRootOrchestrationEnd = TapeEnd
freeTape (NoRootOrchestrationStep step rest excluded tail) = TapeInternal step rest excluded (freeTape tail)
