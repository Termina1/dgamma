module DGamma.CP5L3R23FirstStampedRemove

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| First removal in a suffix starting with this exact live generation.
||| Every skipped source and the removal source carry the same stamp, so
||| a later removal of a reused raw name cannot substitute for this one.
public export
data L3R23FirstStampedRemove :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (child : name) -> RegistrationGeneration name ->
  Nat -> GenerationEnvironment name ->
  {first, finalState : SystemState name key value world error} ->
  Transitions first finalState -> Type where
  L3R23RemoveHere :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {child : name} -> {stamp : RegistrationGeneration name} ->
    {site : Nat} -> {live : GenerationEnvironment name} ->
    {first, middle, finalState : SystemState name key value world error} ->
    (edge : Transition first middle) -> (rest : Transitions middle finalState) ->
    (0 exactStamp : lookupCurrentGeneration @{nameEq} child live = Just stamp) ->
    (0 removes : transitionAction edge = ORemove child) ->
    L3R23FirstStampedRemove nameEq child stamp site live (MoreTransitions edge rest)
  L3R23RemoveLater :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {child : name} -> {stamp : RegistrationGeneration name} ->
    {site : Nat} -> {live : GenerationEnvironment name} ->
    {first, middle, finalState : SystemState name key value world error} ->
    (edge : Transition first middle) -> (rest : Transitions middle finalState) ->
    (0 exactStamp : lookupCurrentGeneration @{nameEq} child live = Just stamp) ->
    (0 doesNotRemove : Not (transitionAction edge = ORemove child)) ->
    L3R23FirstStampedRemove nameEq child stamp (S site)
      (advanceGenerationEnvironment @{nameEq} site (transitionAction edge) live) rest ->
    L3R23FirstStampedRemove nameEq child stamp site live (MoreTransitions edge rest)
