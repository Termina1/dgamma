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
