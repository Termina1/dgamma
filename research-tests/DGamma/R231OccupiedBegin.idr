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

||| Three consecutive successful checks on common cuts cannot insert the
||| overlapping child. None of the four names is constrained.
public export
0 rootBeginChildChecksImpossible :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, actor, child, parent : name) ->
  (rootComponent, childComponent : Component key value world error) ->
  provisionOverlap @{keyEq} (componentProvisions childComponent) (componentProvisions rootComponent) = True ->
  (before, afterRoot, afterBegin, afterChild : SystemState name key value world error) ->
  (rootTag, beginTag, childTag : RuleTag) ->
  checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (OInsert root Root rootComponent) before = Just (rootTag, afterRoot) ->
  checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (LBegin actor) afterRoot = Just (beginTag, afterBegin) ->
  checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (OInsert child (ChildOf parent) childComponent) afterBegin = Just (childTag, afterChild) -> Void
rootBeginChildChecksImpossible {name} {key} {world} {error} {value}
  nameEq keyEq root actor child parent rootComponent childComponent overlaps
  (MkSystemState rootWorld unoccupied) afterRoot (MkSystemState childWorld occupied) afterChild
  rootTag beginTag childTag rootChecked beginChecked childChecked =
  denyChildView (foreignInsertPlanView nameEq keyEq child (ChildOf parent) childComponent
    childWorld occupied childTag afterChild (checkedActionProjects nameEq keyEq
      (OInsert child (ChildOf parent) childComponent) (MkSystemState childWorld occupied) afterChild childTag childChecked))
  where
    0 guardAt : SystemState name key value world error -> Bool
    guardAt state = provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq}
      (componentProvisions childComponent) (bindings (registry state))

    0 guardAfterRoot : {actualTag : RuleTag} -> {out : SystemState name key value world error} ->
      ForeignInsertPlanView name key world error value nameEq keyEq root Root rootComponent
        rootWorld unoccupied actualTag out -> guardAt out = False
    guardAfterRoot (MkForeignInsertPlanView absent _) =
      insertedOverlapDisjointFalse nameEq keyEq root rootComponent (componentProvisions childComponent) unoccupied absent overlaps

    0 guardAfterBegin : guardAt (MkSystemState childWorld occupied) = False
    guardAfterBegin = trans
      (actualBeginPreservesDeclarationGuard nameEq keyEq actor (componentProvisions childComponent)
        afterRoot (MkSystemState childWorld occupied) beginTag beginChecked)
      (guardAfterRoot (foreignInsertPlanView nameEq keyEq root Root rootComponent rootWorld unoccupied
        rootTag afterRoot (checkedActionProjects nameEq keyEq (OInsert root Root rootComponent)
          (MkSystemState rootWorld unoccupied) afterRoot rootTag rootChecked)))

    0 andFalseImpossible : (flag : Bool) -> flag && False = True -> Void
    andFalseImpossible False Refl impossible
    andFalseImpossible True Refl impossible

    0 denyChildView : {actualTag : RuleTag} -> {out : SystemState name key value world error} ->
      ForeignInsertPlanView name key world error value nameEq keyEq child (ChildOf parent) childComponent
        childWorld occupied actualTag out -> Void
    denyChildView (MkForeignInsertPlanView _ guards) =
      andFalseImpossible (parentPresent {name} {key} {value} {world} {error} @{nameEq} (ChildOf parent) occupied)
        (trans (sym (cong (parentPresent {name} {key} {value} {world} {error} @{nameEq}
          (ChildOf parent) occupied &&) guardAfterBegin)) guards)
