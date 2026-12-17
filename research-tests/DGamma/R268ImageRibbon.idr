module DGamma.R268ImageRibbon

import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail

%default total
%unbound_implicits off

||| Native image roster in source traversal order. Positions are not
||| required to increase; adjacency evidence is deliberately separate.
public export
data R268ImageRibbon : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> Transitions initial final -> List Nat -> Type where
  R268ImagesEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
    R268ImageRibbon tape []
  R268ImageThen : {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} -> {at : Nat} ->
    {request : Action name key value world error} -> {tag : RuleTag} -> {points : List Nat} ->
    R239MeasuredSite request tag at tape -> R268ImageRibbon tape points -> R268ImageRibbon tape (at :: points)
