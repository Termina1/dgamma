module DGamma.CP5R217DeletionCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5R216DeletionOrder
import DGamma.CP5R216NativeReplayOrder
import DGamma.CP5R217DeletionImages
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Refine an independently decided nonimage into a path to the exact
||| Delete constructor of this filter, not an arbitrary matching action.
export
0 explainAbsentPhysical :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} ->
  {deletable : Nat -> GenerationEnvironment name -> Action name key value world error -> Type} ->
  {ordinal : Nat} -> {live : GenerationEnvironment name} ->
  {first, last, reached, end, before, after : SystemState name key value world error} ->
  {source : Transitions first last} -> {target : Transitions reached end} ->
  (subseq : GenerationActionSubsequence nameEq deletable ordinal live source target) ->
  {at : Nat} -> {step : Transition before after} -> {action : Action name key value world error} ->
  O19PhysicalAt step at source -> transitionAction step = action ->
  ((j : Nat) -> Not (generationSubsequenceSourceOrdinal subseq j = Just at)) ->
  R217DeletionStop subseq at action
explainAbsentPhysical GenerationActionSubsequenceEnd physical label absent = case physical of {}
explainAbsentPhysical (KeepGenerationAction step remaining out suffix outside same rest) PhysicalHead label absent =
  void (absent Z Refl)
explainAbsentPhysical (KeepGenerationAction step remaining out suffix outside same rest) (PhysicalTail there) label absent =
  R217StopPastKeep (explainAbsentPhysical rest there label (\j, exact => absent (S j) (cong (map S) exact)))
explainAbsentPhysical (DeleteGenerationAction step remaining reason rest) PhysicalHead label absent =
  R217StopAtDelete label
explainAbsentPhysical (DeleteGenerationAction step remaining reason rest) (PhysicalTail there) label absent =
  R217StopPastDelete (explainAbsentPhysical rest there label (\j, exact => absent j (cong (map S) exact)))
