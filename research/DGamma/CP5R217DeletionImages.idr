module DGamma.CP5R217DeletionImages

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceDeletionChainSpike
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total

||| A physical source action erased by this actual generation-aware fold.
||| At the stopping node the very Delete constructor supplies the reason;
||| descending past either constructor advances the original clock and live map.
public export
0 R217ErasedAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, reached, end : SystemState name key value world error} ->
  {nameEq : DecEq name} ->
  {deletable : Nat -> GenerationEnvironment name -> Action name key value world error -> Type} ->
  {ordinal : Nat} -> {live : GenerationEnvironment name} ->
  {source : Transitions first last} -> {target : Transitions reached end} ->
  GenerationActionSubsequence nameEq deletable ordinal live source target ->
  Nat -> Action name key value world error -> Type
R217ErasedAt GenerationActionSubsequenceEnd _ _ = Void
R217ErasedAt (KeepGenerationAction step remaining out suffix outside label rest) Z action = Void
R217ErasedAt (KeepGenerationAction step remaining out suffix outside label rest) (S at) action =
  R217ErasedAt rest at action
R217ErasedAt {deletable} {ordinal} {live} (DeleteGenerationAction step remaining reason rest) Z action =
  (transitionAction step = action, deletable ordinal live action)
R217ErasedAt (DeleteGenerationAction step remaining reason rest) (S at) action =
  R217ErasedAt rest at action

||| A path to an actual Delete constructor. Unlike a nonimage proposition,
||| this is inspectable even when the surrounding filter and clock are abstract.
public export
data R217DeletionStop :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} ->
  {deletable : Nat -> GenerationEnvironment name -> Action name key value world error -> Type} ->
  {ordinal : Nat} -> {live : GenerationEnvironment name} ->
  {first, last, reached, end : SystemState name key value world error} ->
  {source : Transitions first last} -> {target : Transitions reached end} ->
  GenerationActionSubsequence nameEq deletable ordinal live source target ->
  Nat -> Action name key value world error -> Type where
  R217StopAtDelete :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} ->
    {deletable : Nat -> GenerationEnvironment name -> Action name key value world error -> Type} ->
    {ordinal : Nat} -> {live : GenerationEnvironment name} ->
    {first, middle, last, reached, end : SystemState name key value world error} ->
    {step : Transition first middle} -> {remaining : Transitions middle last} ->
    {target : Transitions reached end} ->
    {reason : deletable ordinal live (transitionAction step)} ->
    {rest : GenerationActionSubsequence nameEq deletable (S ordinal)
      (advanceGenerationEnvironment @{nameEq} ordinal (transitionAction step) live) remaining target} ->
    {action : Action name key value world error} ->
    transitionAction step = action ->
    R217DeletionStop (DeleteGenerationAction step remaining reason rest) Z action
  R217StopPastDelete :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} ->
    {deletable : Nat -> GenerationEnvironment name -> Action name key value world error -> Type} ->
    {ordinal : Nat} -> {live : GenerationEnvironment name} ->
    {first, middle, last, reached, end : SystemState name key value world error} ->
    {step : Transition first middle} -> {remaining : Transitions middle last} ->
    {target : Transitions reached end} ->
    {reason : deletable ordinal live (transitionAction step)} ->
    {rest : GenerationActionSubsequence nameEq deletable (S ordinal)
      (advanceGenerationEnvironment @{nameEq} ordinal (transitionAction step) live) remaining target} ->
    {at : Nat} -> {action : Action name key value world error} ->
    R217DeletionStop rest at action ->
    R217DeletionStop (DeleteGenerationAction step remaining reason rest) (S at) action
  R217StopPastKeep :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} ->
    {deletable : Nat -> GenerationEnvironment name -> Action name key value world error -> Type} ->
    {ordinal : Nat} -> {live : GenerationEnvironment name} ->
    {first, middle, last, reached, next, end : SystemState name key value world error} ->
    {step : Transition first middle} -> {remaining : Transitions middle last} ->
    {out : Transition reached next} -> {suffix : Transitions next end} ->
    {outside : Not (deletable ordinal live (transitionAction step))} ->
    {label : transitionAction step = transitionAction out} ->
    {rest : GenerationActionSubsequence nameEq deletable (S ordinal)
      (advanceGenerationEnvironment @{nameEq} ordinal (transitionAction step) live) remaining suffix} ->
    {at : Nat} -> {action : Action name key value world error} ->
    R217DeletionStop rest at action ->
    R217DeletionStop (KeepGenerationAction step remaining out suffix outside label rest) (S at) action
