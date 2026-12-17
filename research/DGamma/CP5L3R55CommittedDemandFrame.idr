module DGamma.CP5L3R55CommittedDemandFrame

import DGamma.Calculus
import DGamma.CP4DeletionFrameCore
import DGamma.CP5L3R52ViewProviderAt
import DGamma.CP5L3R55ProjectedOtherEntries
import DGamma.CP5L3R55ResolveDemandFrame
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| An actual edge preserves committed resolution of a fixed view when
||| none of that view's demanded providers is the owner of the edge. This
||| evaluates a view; it does not assert an installed consumer at either cut.
public export
0 l3r55CommittedDemandFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) -> (view : View name deps) ->
  {before, afterState : SystemState name key value world error} ->
  (edge : Transition before afterState) ->
  ((wanted : key) -> (atKey : Elem wanted deps) ->
    Not (l3r52ViewProviderAt view atKey = actionOwner (transitionAction edge))) ->
  resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    deps view (registry before) =
  resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
    deps view (registry afterState)
l3r55CommittedDemandFrame nameEq keyEq deps view {before} {afterState} edge distinct =
  trans (sym (resolveEffectValuesProjected nameEq keyEq deps view before))
    (trans (l3r55ResolveDemandFrame keyEq deps view
      (projectEffectState @{nameEq} before) (projectEffectState @{nameEq} afterState)
      (\wanted, atKey => l3r55ProjectedOtherEntries nameEq keyEq (l3r52ViewProviderAt view atKey) edge (distinct wanted atKey)))
      (resolveEffectValuesProjected nameEq keyEq deps view afterState))
