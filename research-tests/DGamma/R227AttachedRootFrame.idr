module DGamma.R227AttachedRootFrame

import DGamma.Core
import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5O19InsertionInsertionRowSpike
import DGamma.R227AttachedFirstSource
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Only declared provider provisions matter to this native guard; controls/effect rows need not be equal.
public export
rootEntryProvision :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  Binding name (FiberAt name key value world error) -> CoeffectSpec key
rootEntryProvision (Bind _ fiber) = componentProvisions (fiberComponent fiber)

||| The original Boolean scan entails the guard for each actual binding occurrence.
export
0 rootGuardAtEntry :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (provision : CoeffectSpec key) -> (source : List (Binding name (FiberAt name key value world error))) ->
  (entry : Binding name (FiberAt name key value world error)) -> Elem entry source ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} provision source = True ->
  not (provisionOverlap @{keyEq} provision (rootEntryProvision {name} {key} {world} {error} {value} entry)) = True
rootGuardAtEntry {name} {key} {world} {error} {value} keyEq provision [] entry member _ = void (uninhabited member)
rootGuardAtEntry {name} {key} {world} {error} {value} keyEq provision (Bind n fiber :: rest) _ Here observed =
  boolAndLeft (not (provisionOverlap @{keyEq} provision (componentProvisions (fiberComponent fiber))))
    (provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} provision rest) observed
rootGuardAtEntry {name} {key} {world} {error} {value} keyEq provision (Bind n fiber :: rest) entry (There member) observed =
  rootGuardAtEntry {name} {key} {world} {error} {value} keyEq provision rest entry member
    (boolAndRight (not (provisionOverlap @{keyEq} provision (componentProvisions (fiberComponent fiber))))
      (provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} provision rest) observed)

||| Prove the exact native guard from individual entry laws on the actual local registry.
export
0 rootGuardForEntries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (provision : CoeffectSpec key) -> (target : List (Binding name (FiberAt name key value world error))) ->
  ((entry : Binding name (FiberAt name key value world error)) -> Elem entry target -> not (provisionOverlap @{keyEq} provision (rootEntryProvision {name} {key} {world} {error} {value} entry)) = True) ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} provision target = True
rootGuardForEntries {name} {key} {world} {error} {value} keyEq provision [] _ = Refl
rootGuardForEntries {name} {key} {world} {error} {value} keyEq provision (Bind n fiber :: rest) each =
  boolAndCong (each (Bind n fiber) Here)
    (rootGuardForEntries {name} {key} {world} {error} {value} keyEq provision rest (\entry, later => each entry (There later)))

||| Transport actual fresh-name absence along explicit coverage of target keys by original keys.
export
0 rootCutAbsent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (root : name) -> (source, target : Registry name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} root source = Nothing ->
  ((n : name) -> Elem n (bindingKeys (bindings target)) -> Elem n (bindingKeys (bindings source))) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} root target = Nothing
rootCutAbsent {name} {key} {world} {error} {value} nameEq root
  (MkCoeffectContext source uniqueSource) (MkCoeffectContext target uniqueTarget) absent covers =
  consume (lookupEntries @{nameEq} {value = FiberAt name key value world error} root target) Refl
  where
    0 consume : (observed : Maybe (Fiber name key value world error)) ->
      lookupEntries @{nameEq} {value = FiberAt name key value world error} root target = observed -> observed = Nothing
    consume Nothing _ = Refl
    consume (Just fiber) checked = void (lookupNothingNotElem @{nameEq} root source absent
      (covers root (lookupJustElem @{nameEq} root target fiber checked)))

||| Derive the full target scan from declaration coverage, not from checked replay.
export
0 rootCutDisjoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (provision : CoeffectSpec key) -> (source, target : Registry name key value world error) ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} provision (bindings source) = True ->
  ((entry : Binding name (FiberAt name key value world error)) -> Elem entry (bindings target) ->
    (original : Binding name (FiberAt name key value world error) ** (Elem original (bindings source),
      rootEntryProvision {name} {key} {world} {error} {value} entry = rootEntryProvision {name} {key} {world} {error} {value} original))) ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} provision (bindings target) = True
rootCutDisjoint {name} {key} {world} {error} {value} keyEq provision source target original covers =
  rootGuardForEntries {name} {key} {world} {error} {value} keyEq provision (bindings target) readEntry
  where
    0 readEntry : (entry : Binding name (FiberAt name key value world error)) -> Elem entry (bindings target) -> not (provisionOverlap @{keyEq} provision (rootEntryProvision {name} {key} {world} {error} {value} entry)) = True
    readEntry entry occurrence = case covers entry occurrence of
      (old ** (oldMember, same)) =>
        replace {p = \declared => not (provisionOverlap @{keyEq} provision declared) = True}
          (sym same) (rootGuardAtEntry {name} {key} {world} {error} {value} keyEq provision (bindings source) old oldMember original)

||| Native licensing at an alternative cut from the actual original root edge and independently specified frames.
export
0 sourceRootAtFramedCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root : name) -> (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) -> {middle, finish : SystemState name key value world error} ->
  (step : Transition (MkSystemState ambient source) middle) -> (rest : Transitions middle finish) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions step rest) ->
  transitionAction step = OInsert root Root component ->
  (targetWorld : world) -> (target : Registry name key value world error) ->
  ((n : name) -> Elem n (bindingKeys (bindings target)) -> Elem n (bindingKeys (bindings source))) ->
  ((entry : Binding name (FiberAt name key value world error)) -> Elem entry (bindings target) ->
    (original : Binding name (FiberAt name key value world error) ** (Elem original (bindings source),
      rootEntryProvision {name} {key} {world} {error} {value} entry = rootEntryProvision {name} {key} {world} {error} {value} original))) ->
  registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (MkSystemState targetWorld target) = True ->
  CheckedEarlyApplication name key world error value nameEq keyEq (MkSystemState targetWorld target) (OInsert root Root component) OInsertTag
sourceRootAtFramedCut {name} {key} {world} {error} {value} nameEq keyEq root component ambient source
  step rest aligned labelled targetWorld target coversKeys coversProvisions wellFormed =
  license (sourceRootPlan nameEq keyEq root component ambient source step rest aligned labelled)
  where
    0 license : (lookupFiber {name} {key} {value} {world} {error} @{nameEq} root source = Nothing,
        (provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} (componentProvisions component) (bindings source) = True, transitionTag step = OInsertTag)) ->
      CheckedEarlyApplication name key world error value nameEq keyEq (MkSystemState targetWorld target) (OInsert root Root component) OInsertTag
    license (absent, originalGuard, _) =
      o19InsertFromAbsentGuards nameEq keyEq root Root component targetWorld target
        (rootCutAbsent nameEq root source target absent coversKeys)
        (rootCutDisjoint {name} {key} {world} {error} {value} keyEq (componentProvisions component) source target originalGuard coversProvisions) wellFormed

||| The edge is exactly the checked early evaluator result; no replacement endpoint is accepted.
public export
0 framedRootNativeEdge :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root : name) -> (component : Component key value world error) ->
  {before : SystemState name key value world error} -> (native : CheckedEarlyApplication name key world error value nameEq keyEq before (OInsert root Root component) OInsertTag) ->
  Transition before (earlyApplicationFinal native)
framedRootNativeEdge nameEq keyEq root component native =
  Fired nameEq keyEq (OInsert root Root component) OInsertTag (earlyApplicationChecked native)

||| Literal root input equality on the two actual native edges, separate from endpoint and commutation.
export
0 singletonFramedExternal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root : name) -> (component : Component key value world error) ->
  {before, afterState, alternative : SystemState name key value world error} -> (original : Transition before afterState) ->
  transitionAction original = OInsert root Root component -> (native : CheckedEarlyApplication name key world error value nameEq keyEq alternative (OInsert root Root component) OInsertTag) ->
  SameExternalOrchestration nameEq (MoreTransitions original NoTransitions)
    (MoreTransitions (framedRootNativeEdge nameEq keyEq root component native) NoTransitions)
singletonFramedExternal nameEq keyEq root component original labelled native =
  MatchExternalInput (OInsert root Root component) original NoTransitions (RootInsertStep labelled)
    (framedRootNativeEdge nameEq keyEq root component native) NoTransitions (RootInsertStep Refl)
    labelled Refl SameExternalOrchestrationEnd

||| The first actual forced birth licenses an alternate native step under the stated local frame. Both inputs remain literal.
export
0 sourceFirstAttachedReplays :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {actor : name} ->
  (ambient : world) -> (source : Registry name key value world error) ->
  {first, middle, finish : SystemState name key value world error} ->
  (core : Transitions first (MkSystemState ambient source)) ->
  (step : Transition (MkSystemState ambient source) middle) -> (rest : Transitions middle finish) ->
  (forced : OrderedForcedRootBundle nameEq actor core [] (MoreTransitions step rest)) ->
  (aligned : AlignedTransitions name key world error value nameEq keyEq (appendTransitions core (MoreTransitions step rest))) ->
  (targetWorld : world) -> (target : Registry name key value world error) ->
  ((n : name) -> Elem n (bindingKeys (bindings target)) -> Elem n (bindingKeys (bindings source))) ->
  ((entry : Binding name (FiberAt name key value world error)) -> Elem entry (bindings target) ->
    (original : Binding name (FiberAt name key value world error) ** (Elem original (bindings source),
      rootEntryProvision {name} {key} {world} {error} {value} entry = rootEntryProvision {name} {key} {world} {error} {value} original))) ->
  registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (MkSystemState targetWorld target) = True ->
  (root : name ** component : Component key value world error **
    native : CheckedEarlyApplication name key world error value nameEq keyEq (MkSystemState targetWorld target) (OInsert root Root component) OInsertTag **
    (sourceOccurrence : LocatedActionOccurrence (OInsert root Root component) (appendTransitions core (MoreTransitions step rest)) **
      (AttachedRelease name key world error value nameEq actor core component,
       locatedActionOrdinal sourceOccurrence = transitionCount core,
       SameExternalOrchestration nameEq (MoreTransitions step NoTransitions)
      (MoreTransitions (framedRootNativeEdge nameEq keyEq root component native) NoTransitions))))
sourceFirstAttachedReplays {name} {key} {world} {error} {value} {first} {middle} {actor} nameEq keyEq ambient source core step rest
  (ForcedBundleInsert root component _ _ labelled reason next) aligned targetWorld target keyFrame provisionFrame wellFormed =
  consume (sourceRootAtFramedCut nameEq keyEq root component ambient source step rest
    (snd (alignedAppendSplit core (MoreTransitions step rest) aligned)) labelled
    targetWorld target keyFrame provisionFrame wellFormed)
  where
    0 consume : (native : CheckedEarlyApplication name key world error value nameEq keyEq (MkSystemState targetWorld target) (OInsert root Root component) OInsertTag) ->
      (root : name ** component : Component key value world error **
        native : CheckedEarlyApplication name key world error value nameEq keyEq (MkSystemState targetWorld target) (OInsert root Root component) OInsertTag **
        (sourceOccurrence : LocatedActionOccurrence (OInsert root Root component) (appendTransitions core (MoreTransitions step rest)) **
          (AttachedRelease name key world error value nameEq actor core component,
           locatedActionOrdinal sourceOccurrence = transitionCount core,
           SameExternalOrchestration nameEq (MoreTransitions step NoTransitions)
      (MoreTransitions (framedRootNativeEdge nameEq keyEq root component native) NoTransitions))))
    consume native = (root ** component ** native **
      MkLocatedActionOccurrence (MkSystemState ambient source) middle core step rest labelled Refl **
      (firstReasonReleased reason, Refl, singletonFramedExternal nameEq keyEq root component step labelled native))
sourceFirstAttachedReplays nameEq keyEq ambient source core step rest (ForcedBundleRetire _ _ _ _ prior _ _ _ _) _ _ _ _ _ _ =
  void (uninhabited prior)
sourceFirstAttachedReplays nameEq keyEq ambient source core step rest (ForcedBundleRemove _ _ _ _ prior _ _ _ _) _ _ _ _ _ _ =
  void (uninhabited prior)

||| Append the actually checked root edge to a supplied typed alternative arrivedPrefix. No overall serial replay is inferred.
export
0 sourceFirstAttachedAtPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {actor : name} ->
  (ambient : world) -> (source : Registry name key value world error) ->
  {first, middle, finish : SystemState name key value world error} ->
  (core : Transitions first (MkSystemState ambient source)) ->
  (step : Transition (MkSystemState ambient source) middle) -> (rest : Transitions middle finish) ->
  (forced : OrderedForcedRootBundle nameEq actor core [] (MoreTransitions step rest)) ->
  (aligned : AlignedTransitions name key world error value nameEq keyEq (appendTransitions core (MoreTransitions step rest))) ->
  (targetWorld : world) -> (target : Registry name key value world error) ->
  ((n : name) -> Elem n (bindingKeys (bindings target)) -> Elem n (bindingKeys (bindings source))) ->
  ((entry : Binding name (FiberAt name key value world error)) -> Elem entry (bindings target) ->
    (original : Binding name (FiberAt name key value world error) ** (Elem original (bindings source),
      rootEntryProvision {name} {key} {world} {error} {value} entry = rootEntryProvision {name} {key} {world} {error} {value} original))) ->
  registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (MkSystemState targetWorld target) = True ->
  (arrivedPrefix : Transitions first (MkSystemState targetWorld target)) ->
  (root : name ** component : Component key value world error **
    native : CheckedEarlyApplication name key world error value nameEq keyEq (MkSystemState targetWorld target) (OInsert root Root component) OInsertTag **
    (birth : LocatedActionOccurrence (OInsert root Root component)
        (appendTransitions arrivedPrefix (MoreTransitions (framedRootNativeEdge nameEq keyEq root component native) NoTransitions)) **
      (AttachedRelease name key world error value nameEq actor core component,
       locatedActionOrdinal birth = transitionCount arrivedPrefix,
       SameExternalOrchestration nameEq (MoreTransitions step NoTransitions)
      (MoreTransitions (framedRootNativeEdge nameEq keyEq root component native) NoTransitions))))
sourceFirstAttachedAtPrefix nameEq keyEq ambient source core step rest forced aligned targetWorld target keyFrame provisionFrame wellFormed arrivedPrefix =
  case sourceFirstAttachedReplays nameEq keyEq ambient source core step rest forced aligned targetWorld target keyFrame provisionFrame wellFormed of
    (root ** component ** native ** original ** (reason, originalSlot, literal)) =>
      (root ** component ** native **
        MkLocatedActionOccurrence (MkSystemState targetWorld target) (earlyApplicationFinal native) arrivedPrefix
          (framedRootNativeEdge nameEq keyEq root component native) NoTransitions Refl Refl **
        (reason, Refl, literal))
