module DGamma.R259InspectNeighbor

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19StableRootsSpike
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R259NeighborView
import Decidable.Equality

%default total
%unbound_implicits off

public export
r259InspectNeighbor : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (before : SystemState name key value world error) ->
  {afterState : SystemState name key value world error} -> (edge : Transition before afterState) ->
  R259NeighborView nameEq edge
r259InspectNeighbor {name} {key} {world} {error} {value} nameEq before edge =
  classify (r259ReadActivation (transitionAction edge) (transitionTag edge)) Refl
  where
    classify : (observed : Maybe (R259ActivationKind (transitionAction edge) (transitionTag edge))) ->
      (0 readback : r259ReadActivation (transitionAction edge) (transitionTag edge) = observed) ->
      R259NeighborView nameEq edge
    classify (Just activation) _ = R259ActivationNeighbor activation
    classify Nothing readback = case classifyStableStep nameEq before edge of
      NativeRoot root => R259ExternalNeighbor root
      NativeInternal internal => R259UnsupportedNeighbor internal readback
