module DGamma.R247ExactLifecycleMark

import DGamma.Calculus
import DGamma.CP3
import DGamma.R247LifecycleMark
import DGamma.R247LifecycleMarkView
import DGamma.R247ObserveLifecycleMark
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r247ExactLifecycleMark :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  {before, afterState : SystemState name key value world error} -> (edge : Transition before afterState) ->
  isLifecycleAction (transitionAction edge) = True ->
  ((transitionActor edge = selected -> r247LifecycleMark nameEq selected edge = Just True),
   (Not (transitionActor edge = selected) -> r247LifecycleMark nameEq selected edge = Just False))
r247ExactLifecycleMark nameEq selected edge life = observe (r247ObserveLifecycleMark nameEq selected edge)
  where
    0 observe : {mark : Maybe Bool} -> R247LifecycleMarkView selected edge mark ->
      ((transitionActor edge = selected -> mark = Just True), (Not (transitionActor edge = selected) -> mark = Just False))
    observe (R247NonLifecycle notLife) = void (case trans (sym notLife) life of Refl impossible)
    observe (R247SelectedLifecycle _ same) = (\_ => Refl, \other => void (other same))
    observe (R247ForeignLifecycle _ other) = (\same => void (other same), \_ => Refl)
