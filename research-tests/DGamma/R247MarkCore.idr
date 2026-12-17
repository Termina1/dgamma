module DGamma.R247MarkCore

import DGamma.Calculus
import DGamma.CP3
import DGamma.R247LifecycleMark
import DGamma.R247LifecycleWord
import DGamma.R247LifecycleMarkView
import DGamma.R247ObserveLifecycleMark
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| All cells of the production core, including owned orchestration,
||| exclude foreign lifecycle. Child control ownership is not equated to
||| its raw action name.
public export
0 r247MarkCore :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> ActorLifecycleCore nameEq selected trace ->
  All (\mark => Not (mark = Just False)) (r247LifecycleWord nameEq selected trace)
r247MarkCore {name} {key} {world} {error} {value} nameEq selected grammar = scan grammar
  where
    0 safe : {a, b : SystemState name key value world error} -> (edge : Transition a b) ->
      (isLifecycleAction (transitionAction edge) = True -> transitionActor edge = selected) ->
      Not (r247LifecycleMark nameEq selected edge = Just False)
    safe edge owned = observed (r247ObserveLifecycleMark nameEq selected edge)
      where
        0 observed : {mark : Maybe Bool} -> R247LifecycleMarkView selected edge mark -> Not (mark = Just False)
        observed (R247NonLifecycle _) equal = case equal of Refl impossible
        observed (R247SelectedLifecycle _ _) equal = case equal of Refl impossible
        observed (R247ForeignLifecycle life foreignOwner) _ = foreignOwner (owned life)

    0 scan : {a, b : SystemState name key value world error} -> {tape : Transitions a b} ->
      ActorLifecycleCore nameEq selected tape -> All (\mark => Not (mark = Just False)) (r247LifecycleWord nameEq selected tape)
    scan CoreLifecycleEnd = []
    scan (CoreLifecycleStep step _ _ owned tail) = safe step (\_ => owned) :: scan tail
    scan (CoreYieldedRegistrationStep step _ exact tail) = safe step (\life =>
      void (case trans (sym (cong isLifecycleAction exact)) life of Refl impossible)) :: scan tail
    scan (CoreChildRetireStep step _ _ _ _ _ exact tail) = safe step (\life =>
      void (case trans (sym (cong isLifecycleAction exact)) life of Refl impossible)) :: scan tail
    scan (CoreChildRemoveStep step _ _ _ _ _ exact tail) = safe step (\life =>
      void (case trans (sym (cong isLifecycleAction exact)) life of Refl impossible)) :: scan tail
