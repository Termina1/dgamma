module DGamma.R227AttachedFirstSource

import DGamma.Core
import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The first forced birth cannot cite an earlier root in an empty bundle.
export
0 firstReasonReleased :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, finish : SystemState name key value world error} -> {core : Transitions first finish} ->
  {component : Component key value world error} ->
  AttachedReason nameEq actor core [] component ->
  AttachedRelease name key world error value nameEq actor core component
firstReasonReleased (KeyReleased actualRelease) = actualRelease
firstReasonReleased (EarlierForcedRoot prior) = void (uninhabited prior)

||| Read the first forced root from the true original bundle. Its public
||| occurrence owns the supplied core as actual prefix, not a word search.
export
0 sourceFirstForcedAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, cut, end : SystemState name key value world error} ->
  (core : Transitions first cut) -> (bundle : Transitions cut end) ->
  OrderedForcedRootBundle nameEq actor core [] bundle ->
  {restWidth : Nat} -> transitionCount bundle = S restWidth ->
  (root : name ** component : Component key value world error **
    occurrence : LocatedActionOccurrence (OInsert root Root component) (appendTransitions core bundle) **
    (AttachedRelease name key world error value nameEq actor core component,
     actionBeforeState occurrence = cut,
     locatedActionOrdinal occurrence = transitionCount core))
sourceFirstForcedAt core NoTransitions ForcedBundleEnd Refl impossible
sourceFirstForcedAt {cut} core _ (ForcedBundleInsert {middle} root component step rest labelled reason tail) _ =
  (root ** component ** MkLocatedActionOccurrence cut middle core step rest labelled Refl **
    (firstReasonReleased reason, Refl, Refl))
sourceFirstForcedAt core _ (ForcedBundleRetire _ _ _ _ prior _ _ _ _) _ = void (uninhabited prior)
sourceFirstForcedAt core _ (ForcedBundleRemove _ _ _ _ prior _ _ _ _) _ = void (uninhabited prior)

||| Project the actual native root licensing facts from the aligned original
||| checked edge, not by accepting a successful alternate evaluator result.
export
0 sourceRootPlan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (root : name) -> (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  {middle, finish : SystemState name key value world error} ->
  (step : Transition (MkSystemState ambient source) middle) -> (rest : Transitions middle finish) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions step rest) ->
  transitionAction step = OInsert root Root component ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} root source = Nothing,
   (provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq}
      (componentProvisions component) (bindings source) = True,
    transitionTag step = OInsertTag))
sourceRootPlan {name} {key} {world} {error} {value} nameEq keyEq root component ambient source {middle} _ _
  (AlignedStep action tag checked _ _) labelled = case labelled of
    Refl => consume (foreignInsertPlanView nameEq keyEq root Root component ambient source tag middle
      (checkedActionProjects nameEq keyEq (OInsert root Root component) (MkSystemState ambient source) middle tag checked))
      where
        0 consume : {observedTag : RuleTag} -> {observedTarget : SystemState name key value world error} ->
          ForeignInsertPlanView name key world error value nameEq keyEq root Root component ambient source observedTag observedTarget ->
          (lookupFiber {name} {key} {value} {world} {error} @{nameEq} root source = Nothing,
           (provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq}
              (componentProvisions component) (bindings source) = True, observedTag = OInsertTag))
        consume (MkForeignInsertPlanView absent guard) = (absent, guard, Refl)
