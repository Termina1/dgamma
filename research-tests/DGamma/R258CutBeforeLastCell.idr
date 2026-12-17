module DGamma.R258CutBeforeLastCell

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Read compatibility just before the final native cell on its exact
||| availability trail. Both declaration guards and the external-order
||| barrier are explicit; earlier states are skipped, not abstracted away.
public export
0 r258CutBeforeLastCell :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (component : Component key value world error) ->
  {initial, first, last : SystemState name key value world error} ->
  (front : Transitions initial first) -> (edge : Transition first last) ->
  (trail : AvailabilityTrace name key world error value (appendTransitions front (MoreTransitions edge NoTransitions))) ->
  rootCutCompatible name key world error value nameEq keyEq component (transitionCount front) trail =
    (rootDeclaredProvisionsFree name key world error value keyEq component first &&
      not (rootInputAtSource name key world error value nameEq (transitionAction edge) first) &&
      rootDeclaredProvisionsFree name key world error value keyEq component last)
r258CutBeforeLastCell nameEq keyEq component NoTransitions (Fired _ _ _ _ _)
    (AvailabilityStep _ _ _ (AvailabilityEnd _)) = Refl
r258CutBeforeLastCell nameEq keyEq component (MoreTransitions _ rest) edge (AvailabilityStep _ _ _ trail) =
  r258CutBeforeLastCell nameEq keyEq component rest edge trail
