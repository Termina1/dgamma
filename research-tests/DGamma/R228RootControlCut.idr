module DGamma.R228RootControlCut

import DGamma.Core
import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5O19InsertionInsertionRowSpike
import DGamma.R227AttachedFirstSource
import DGamma.R227AttachedRootFrame
import DGamma.R228RootControlLicense
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the root license from its original aligned native edge. Transfer it
||| directly across one original successful control, opposing no target oracle.
public export
0 rootAtControlCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, removed : name) ->
  (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  {middle, finish : SystemState name key value world error} ->
  (step : Transition (MkSystemState ambient source) middle) -> (rest : Transitions middle finish) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions step rest) ->
  transitionAction step = OInsert root Root component ->
  (targetWorld : world) -> (target : Registry name key value world error) ->
  checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (ORemove removed) (MkSystemState ambient source) = Just (ORemoveTag, MkSystemState targetWorld target) ->
  CheckedEarlyApplication name key world error value nameEq keyEq
    (MkSystemState targetWorld target) (OInsert root Root component) OInsertTag
rootAtControlCut {name} {key} {world} {error} {value} nameEq keyEq root removed component
  ambient source step rest aligned labelled targetWorld target removedChecked =
  case sourceRootPlan nameEq keyEq root component ambient source step rest aligned labelled of
    (absent, disjoint, originalTag) =>
      case removeRootCut nameEq keyEq (componentProvisions component) root removed ambient source
        (MkSystemState targetWorld target) removedChecked absent disjoint of
        (fresh, guarded, reached) =>
          o19InsertFromAbsentGuards nameEq keyEq root Root component targetWorld target fresh guarded reached
