module DGamma.CP5L3R47OrdinaryAccumulatorField

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List

%default total
%unbound_implicits off

||| The exact remaining R45 field, with the original Active-branch guards.
||| AccumulatorRelated compares inverse results on every local input, not
||| only their actual end tables or the one reached state.
public export
0 L3R47OrdinaryAccumulatorField :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (cellL, cellR : Fiber name key value world error) ->
  fiberComponent cellL = fiberComponent cellR -> Type
L3R47OrdinaryAccumulatorField {name} {key} {value} {world} {error}
    (MkFiber component _ _ _ lifeL) (MkFiber _ _ _ _ lifeR) Refl =
  (undoL, undoR : LocalState key value world (componentProvisions component) ->
    LocalState key value world (componentProvisions component)) ->
  (viewL, viewR : View name (dependencies (componentDependencies component))) ->
  lifeL = Active {error} undoL viewL -> lifeR = Active {error} undoR viewR ->
  AccumulatorRelated undoL undoR
