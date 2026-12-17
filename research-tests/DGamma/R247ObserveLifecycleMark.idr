module DGamma.R247ObserveLifecycleMark

import DGamma.Calculus
import DGamma.CP3
import DGamma.R247LifecycleMark
import DGamma.R247LifecycleMarkView
import Decidable.Equality

%default total
%unbound_implicits off

||| Recover the actual branch proofs for this marked physical cell.
public export
0 r247ObserveLifecycleMark :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  {before, afterState : SystemState name key value world error} ->
  (edge : Transition before afterState) ->
  R247LifecycleMarkView selected edge (r247LifecycleMark nameEq selected edge)
r247ObserveLifecycleMark nameEq selected edge = readLife (isLifecycleAction (transitionAction edge)) Refl
  where
    0 readLife : (observed : Bool) -> isLifecycleAction (transitionAction edge) = observed ->
      R247LifecycleMarkView selected edge (r247LifecycleMark nameEq selected edge)
    readLife False exact = rewrite exact in R247NonLifecycle exact
    readLife True exact = readOwner (decEq @{nameEq} (transitionActor edge) selected) Refl
      where
        0 readOwner : (observed : Dec (transitionActor edge = selected)) ->
          decEq @{nameEq} (transitionActor edge) selected = observed ->
          R247LifecycleMarkView selected edge (r247LifecycleMark nameEq selected edge)
        readOwner (Yes same) decision = rewrite exact in rewrite decision in R247SelectedLifecycle exact same
        readOwner (No distinct) decision = rewrite exact in rewrite decision in R247ForeignLifecycle exact distinct
