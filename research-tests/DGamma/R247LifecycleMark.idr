module DGamma.R247LifecycleMark

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Drop orchestration; distinguish selected and foreign lifecycle cells.
||| This projection is for a contiguity obstruction, not occurrence identity.
public export
r247LifecycleMark :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  {before, afterState : SystemState name key value world error} ->
  Transition before afterState -> Maybe Bool
r247LifecycleMark nameEq selected edge =
  if isLifecycleAction (transitionAction edge) then
    case decEq @{nameEq} (transitionActor edge) selected of
      Yes _ => Just True
      No _ => Just False
  else Nothing
