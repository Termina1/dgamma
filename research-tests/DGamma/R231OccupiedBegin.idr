module DGamma.R231OccupiedBegin

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionSelectedForeignLifecycleBegin
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP4DeletionRelationalActionOrchestration
import DGamma.CP4ProgressProgramBound
import DGamma.R230SerialRootBegin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The inserted declaration occupies a key even before the fiber is active.
public export
0 insertedOverlapDisjointFalse :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root : name) ->
  (rootComponent : Component key value world error) -> (query : CoeffectSpec key) ->
  (source : Registry name key value world error) ->
  (0 absent : lookupFiber @{nameEq} root source = Nothing) ->
  provisionOverlap @{keyEq} query (componentProvisions rootComponent) = True ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} query
    (bindings (insertBinding @{nameEq} root (freshFiber rootComponent Root) source absent)) = False
insertedOverlapDisjointFalse {name} {key} {world} {error} {value}
  nameEq keyEq root rootComponent query source absent overlaps =
  rewrite insertBindingRuntimeBindings nameEq root (freshFiber rootComponent Root) source absent in
  rewrite overlaps in Refl

||| A real checked Begin preserves the declaration guard for every query.
||| No distinctness between the opening actor and a declaration owner is used.
public export
0 actualBeginPreservesDeclarationGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (query : CoeffectSpec key) ->
  (source, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LBegin actor) source = Just (tag, afterState) ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} query (bindings (registry afterState)) =
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} query (bindings (registry source))
actualBeginPreservesDeclarationGuard {name} {key} {world} {error} {value}
  nameEq keyEq actor query (MkSystemState ambient source) afterState tag checked =
  consumeOwner (lifecycleActorPresent nameEq keyEq (LBegin actor) (MkSystemState ambient source)
    afterState tag raw Refl)
  where
    0 raw : applyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LBegin actor) (MkSystemState ambient source) = Just (tag, afterState)
    raw = checkedActionProjects nameEq keyEq (LBegin actor) (MkSystemState ambient source) afterState tag checked

    0 guardAt : SystemState name key value world error -> Bool
    guardAt state = provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} query (bindings (registry state))

    0 guardAfterReplacement : (old, next : Fiber name key value world error) ->
      (entries : Registry name key value world error) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor entries = Just old ->
      componentProvisions (fiberComponent next) = componentProvisions (fiberComponent old) ->
      guardAt (MkSystemState ambient (replaceBinding @{nameEq} actor next entries)) =
      guardAt (MkSystemState ambient entries)
    guardAfterReplacement old next (MkCoeffectContext entries distinct) found same =
      beginReplaceProvisionGuard nameEq keyEq query actor old next entries found same

    0 consumeView : {owner : Fiber name key value world error} ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor source = Just owner ->
      ForeignBeginPlanView name key world error value nameEq keyEq actor ambient source owner tag afterState ->
      guardAt afterState = guardAt (MkSystemState ambient source)
    consumeView found (MkForeignBeginPlanView {component} {parent} {table} snapshot ownerShape _ _ afterShape) =
      trans (cong guardAt (sym afterShape))
        (guardAfterReplacement
          (MkFiber component parent False table (Inactive Nothing))
          (MkFiber component parent False table (Reloading (componentProgram component) id snapshot))
          source (trans found (cong Just ownerShape)) Refl)

    0 consumeOwner : (owner : Fiber name key value world error **
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor source = Just owner) ->
      guardAt afterState = guardAt (MkSystemState ambient source)
    consumeOwner (owner ** found) = consumeView found
      (foreignBeginPlanView nameEq keyEq actor ambient source owner found tag afterState raw)
