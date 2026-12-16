module DGamma.CP5L3R35GeneratedCoordinates

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Exhaust only actual generated queries at this endpoint. Neither root
||| membership nor presence at a raw key by itself is sufficient to enter.
public export
L3R35GeneratedCoordinates : {end : SystemState Nat Void (const Unit) Unit Void} ->
  DecEq Nat -> GenerationEnvironment Nat -> Nat -> Nat -> Type
L3R35GeneratedCoordinates {end} nameEq live soleActor soleSite =
  (actor, site, parent : Nat) ->
  (cell : Fiber Nat Void (const Unit) Unit Void) ->
  (0 current : lookupCurrentGeneration @{nameEq} actor live = Just (MkRegistrationGeneration actor site)) ->
  (0 present : lookupFiber @{nameEq} actor (registry end) = Just cell) ->
  (0 generated : fiberParent cell = ChildOf parent) ->
  MkRegistrationGeneration actor site = MkRegistrationGeneration soleActor soleSite
