module DGamma.CP5O19WholeRootObstructionSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Only root births enter the projected input word. Root controls, yielded
||| births and lifecycle actions contribute nothing to this projection.
public export
o19RootBirthHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> List name
o19RootBirthHead (OInsert root Root component) = [root]
o19RootBirthHead (OInsert child (ChildOf parent) component) = []
o19RootBirthHead (ORetire owner) = []
o19RootBirthHead (ORemove owner) = []
o19RootBirthHead (LBegin owner) = []
o19RootBirthHead (LAdvance owner) = []
o19RootBirthHead (LDivert owner) = []
o19RootBirthHead (LLeave owner) = []
o19RootBirthHead (LUnload owner) = []

public export
0 o19RootBirthWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  Transitions first last -> List name
o19RootBirthWord NoTransitions = []
o19RootBirthWord (MoreTransitions step rest) =
  o19RootBirthHead (transitionAction step) ++ o19RootBirthWord rest

0 o19InternalBirthHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, next : SystemState name key value world error} ->
  (step : Transition first next) -> (RootOrchestrationStep nameEq step -> Void) ->
  o19RootBirthHead (transitionAction step) = []
o19InternalBirthHead step excluded = actionShape (transitionAction step) Refl
  where
    0 actionShape : (observed : Action name key value world error) ->
      transitionAction step = observed -> o19RootBirthHead observed = []
    actionShape (OInsert root Root component) exact = void (excluded (RootInsertStep exact))
    actionShape (OInsert child (ChildOf parent) component) exact = Refl
    actionShape (ORetire owner) exact = Refl
    actionShape (ORemove owner) exact = Refl
    actionShape (LBegin owner) exact = Refl
    actionShape (LAdvance owner) exact = Refl
    actionShape (LDivert owner) exact = Refl
    actionShape (LLeave owner) exact = Refl
    actionShape (LUnload owner) exact = Refl

export
0 o19ExternalPreservesRootBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {a, b, c, d : SystemState name key value world error} ->
  {original : Transitions a b} -> {swapped : Transitions c d} ->
  SameExternalOrchestration nameEq original swapped ->
  o19RootBirthWord original = o19RootBirthWord swapped
o19ExternalPreservesRootBirths SameExternalOrchestrationEnd = Refl
o19ExternalPreservesRootBirths (SkipLeftInternal step rest excluded tail) =
  rewrite o19InternalBirthHead step excluded in o19ExternalPreservesRootBirths tail
o19ExternalPreservesRootBirths (SkipRightInternal step rest excluded tail) =
  rewrite o19InternalBirthHead step excluded in o19ExternalPreservesRootBirths tail
o19ExternalPreservesRootBirths (MatchExternalInput action left leftRest leftRoot right rightRest rightRoot leftExact rightExact tail) =
  rewrite leftExact in rewrite rightExact in
    cong (o19RootBirthHead action ++) (o19ExternalPreservesRootBirths tail)

0 o19RootBirthWordAppend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b, c : SystemState name key value world error} ->
  (prior : Transitions a b) -> (later : Transitions b c) ->
  o19RootBirthWord (appendTransitions prior later) = o19RootBirthWord prior ++ o19RootBirthWord later
o19RootBirthWordAppend NoTransitions later = Refl
o19RootBirthWordAppend (MoreTransitions step rest) later =
  trans (cong (o19RootBirthHead (transitionAction step) ++) (o19RootBirthWordAppend rest later))
    (appendAssociative (o19RootBirthHead (transitionAction step)) (o19RootBirthWord rest) (o19RootBirthWord later))

0 o19StripBirthPrefix :
  {item : Type} -> (prior : List item) -> {left, right : List item} ->
  prior ++ left = prior ++ right -> left = right
o19StripBirthPrefix [] equal = equal
o19StripBirthPrefix (head :: rest) equal = o19StripBirthPrefix rest (cong (drop 1) equal)
