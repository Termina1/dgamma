module DGamma.R247MarkActorBody

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R247LifecycleMark
import DGamma.R247LifecycleWord
import DGamma.R247LifecycleWordAppend
import DGamma.R247LifecycleMarkView
import DGamma.R247ObserveLifecycleMark
import DGamma.R247MarkCore
import DGamma.R247BundleHasNoLifecycle
import Data.List
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r247MarkActorBody :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (selected : name) ->
  {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> ActorLifecycleOnly nameEq selected trace ->
  All (\mark => Not (mark = Just False)) (r247LifecycleWord nameEq selected trace)
r247MarkActorBody nameEq selected (ActorWithoutForcedRoots core grammar) = r247MarkCore nameEq selected grammar
r247MarkActorBody {name} {key} {world} {error} {value} nameEq selected (ActorWithForcedRoots core grammar bundle ordered) =
  replace {p = All (\mark => Not (mark = Just False))} (sym (r247LifecycleWordAppend nameEq selected core bundle))
    (glue (r247MarkCore nameEq selected grammar) (scan ordered))
  where
    0 glue : {left, right : List (Maybe Bool)} ->
      All (\mark => Not (mark = Just False)) left -> All (\mark => Not (mark = Just False)) right ->
      All (\mark => Not (mark = Just False)) (left ++ right)
    glue [] rhs = rhs
    glue (head :: rest) rhs = head :: glue rest rhs

    0 harmless : {a, b : SystemState name key value world error} -> {edge : Transition a b} ->
      isLifecycleAction (transitionAction edge) = False ->
      {mark : Maybe Bool} -> R247LifecycleMarkView selected edge mark -> Not (mark = Just False)
    harmless _ (R247NonLifecycle _) equal = case equal of Refl impossible
    harmless _ (R247SelectedLifecycle _ _) equal = case equal of Refl impossible
    harmless notLifecycle (R247ForeignLifecycle lifecycle _) _ =
      case trans (sym notLifecycle) lifecycle of Refl impossible

    0 scan : {a, b : SystemState name key value world error} -> {roots : List name} -> {tape : Transitions a b} ->
      OrderedForcedRootBundle nameEq selected core roots tape ->
      All (\mark => Not (mark = Just False)) (r247LifecycleWord nameEq selected tape)
    scan ForcedBundleEnd = []
    scan packet@(ForcedBundleInsert _ _ edge _ _ _ rest) =
      harmless (r247BundleHasNoLifecycle packet OccursHere) (r247ObserveLifecycleMark nameEq selected edge) :: scan rest
    scan packet@(ForcedBundleRetire _ _ edge _ _ _ _ _ rest) =
      harmless (r247BundleHasNoLifecycle packet OccursHere) (r247ObserveLifecycleMark nameEq selected edge) :: scan rest
    scan packet@(ForcedBundleRemove _ _ edge _ _ _ _ _ rest) =
      harmless (r247BundleHasNoLifecycle packet OccursHere) (r247ObserveLifecycleMark nameEq selected edge) :: scan rest
