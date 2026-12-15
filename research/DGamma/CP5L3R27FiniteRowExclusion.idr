module DGamma.CP5L3R27FiniteRowExclusion

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| A finite row can be ruled out by the real stamp's non-discard,
||| an actual Root cell, or a mismatch on an observation of its component.
||| No decision on equality of component functions is assumed.
public export
0 L3R27FiniteRowExclusion :
  {name, key, world, error, observed : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  GenerationEnvironment name -> List (RegistrationGeneration name) ->
  SystemState name key value world error -> (name, RegistrationGeneration name) ->
  (Component key value world error -> observed) -> observed -> Type
L3R27FiniteRowExclusion {name} {key} {world} {error} nameEq live discarded finalState (actor, stamp) observe wanted =
  Either (lookupCurrentGeneration @{nameEq} actor live = Just stamp, Not (Elem stamp discarded))
    (actual : Fiber name key value world error **
      (lookupFiber @{nameEq} actor (registry finalState) = Just actual,
       Either (fiberParent actual = Root) (Not (observe (fiberComponent actual) = wanted))))
