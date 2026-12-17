module DGamma.CP5L3R23PhysicalClassification

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23ClosingCut
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| First-stage readback from one unilateral scan. The retained lookup
||| remembers the physical stamp but leaves cut reconstruction to R22.
public export
L3R23PhysicalClassification :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  (whole : Transitions initial finalState) ->
  (events : List (RegistrationEvent name key world error value)) ->
  (child, parent : name) -> (component : Component key value world error) -> (site : Nat) -> Type
L3R23PhysicalClassification {name} {key} {world} {error} {value}
  nameEq whole events child parent component site =
  Either
    (event : RegistrationEvent name key world error value **
      ( Elem event events,
        eventChild event = child,
        eventParent event = parent,
        eventComponent event = component,
        eventChildGeneration event = MkRegistrationGeneration child site ))
    (L3R23ClosingCut nameEq whole child parent component site)
