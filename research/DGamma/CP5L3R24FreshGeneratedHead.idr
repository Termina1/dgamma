module DGamma.CP5L3R24FreshGeneratedHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R17FreshAtCheckedInsert
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the fresh generated cell from the checked edge at a native birth cut.
public export
0 l3r24FreshGeneratedHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, middle, finalState : SystemState name key value world error} ->
  {edge : Transition first middle} -> {rest : Transitions middle finalState} ->
  (child, parent : name) -> (component : Component key value world error) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge rest) ->
  transitionAction edge = OInsert child (ChildOf parent) component ->
  lookupFiber @{nameEq} child (registry middle) = Just (freshFiber component (ChildOf parent))
l3r24FreshGeneratedHead {name} {key} {world} {error} {value} {nameEq} {keyEq} {first} {middle}
  child parent component (AlignedStep action tag checked _ _) shape =
    snd (l3r17FreshAtCheckedInsert nameEq keyEq child (ChildOf parent) component first middle tag
      (replace {p = \op => checkedApplyAction @{nameEq} @{keyEq} op first = Just (tag, middle)} shape checked))
