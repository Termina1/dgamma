module DGamma.R230SerialRootBegin

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionSelectedForeignLifecycleBegin
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R227AttachedFirstSource
import DGamma.R227AttachedRootFrame
import DGamma.R228RootRemoveAlgebra
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Replay the evaluator's exact Begin shape from readback of its original
||| row and resolver. The resulting accumulator is the typed identity.
public export
0 beginRawFromSnapshot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  (reader : Component key value world error) -> (parent : Parent name) ->
  (table : OwnedTable key value (componentProvisions reader)) ->
  (snapshot : View name (dependencies (componentDependencies reader))) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor source =
    Just (MkFiber reader parent False table (Inactive Nothing)) ->
  resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (dependencies (componentDependencies reader)) source = Just snapshot ->
  applyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LBegin actor)
    (MkSystemState ambient source) = Just (LBeginTag,
      MkSystemState ambient (replaceBinding @{nameEq} actor
        (MkFiber reader parent False table (Reloading (componentProgram reader) id snapshot)) source))
beginRawFromSnapshot nameEq keyEq actor ambient source reader parent table snapshot owner resolved =
  rewrite owner in rewrite resolved in Refl

||| A runtime replacement of a genuinely present row does not change the
||| provision envelope when the replacement carries the same declaration.
public export
0 beginReplaceProvisionGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (rootSpec : CoeffectSpec key) ->
  (actor : name) -> (old, next : Fiber name key value world error) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  lookupEntries @{nameEq} actor entries = Just old ->
  componentProvisions (fiberComponent next) = componentProvisions (fiberComponent old) ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} rootSpec
    (replaceEntries @{nameEq} actor next entries) =
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} rootSpec entries
beginReplaceProvisionGuard nameEq keyEq rootSpec actor old next [] found same =
  void (nothingIsNotJust found)
beginReplaceProvisionGuard {name} {key} {world} {error} {value} nameEq keyEq rootSpec actor old next
  (Bind other current :: rest) found same =
    consume (decEq @{nameEq} actor other) Refl found
  where
    0 consume : (obs : Dec (actor = other)) -> (decEq @{nameEq} actor other = obs) ->
      lookupEntries @{nameEq} actor (Bind other current :: rest) = Just old ->
      provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} rootSpec
        (replaceEntries @{nameEq} actor next (Bind other current :: rest)) =
      provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} rootSpec (Bind other current :: rest)
    consume (No different) exact observed = rewrite exact in
      cong (not (provisionOverlap @{keyEq} rootSpec (componentProvisions (fiberComponent current))) &&)
        (beginReplaceProvisionGuard nameEq keyEq rootSpec actor old next rest (trans (sym (lookupTail exact)) observed) same)
      where
        0 lookupTail : (decEq @{nameEq} actor other = No different) ->
          lookupEntries @{nameEq} actor (Bind other current :: rest) = lookupEntries @{nameEq} actor rest
        lookupTail tailEq = rewrite tailEq in Refl
    consume (Yes match) exact observed = case match of
      Refl => rewrite exact in rewrite same in
        case justInjective (trans (sym (lookupHead exact)) observed) of Refl => Refl
      where
        0 lookupHead : (decEq @{nameEq} actor actor = Yes Refl) ->
          lookupEntries @{nameEq} actor (Bind actor current :: rest) = Just current
        lookupHead headEq = rewrite headEq in Refl

||| Transport the actual root guard through a registry runtime update,
||| without identifying whole proof-carrying registries.
public export
0 beginRootGuardAfterSnapshot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (rootSpec : CoeffectSpec key) ->
  (actor : name) -> (old, next : Fiber name key value world error) ->
  (source : Registry name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor source = Just old ->
  componentProvisions (fiberComponent next) = componentProvisions (fiberComponent old) ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} rootSpec (bindings source) = True ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} rootSpec
    (bindings (replaceBinding @{nameEq} {value = FiberAt name key value world error} actor next source)) = True
beginRootGuardAfterSnapshot nameEq keyEq rootSpec actor old next (MkCoeffectContext entries unique) found same guards =
  trans (beginReplaceProvisionGuard nameEq keyEq rootSpec actor old next entries found same) guards

||| Both source and alternative onsets carry the same full reader row,
||| dependency view and Reloading payload at their own native endpoints.
||| The reordered path starts at the original pre-insert cut.
||| The root runs after the returned Begin, at its target.
public export
record SerialRootBeginCrossing
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  (root, actor : name) (component : Component key value world error)
  (ambient : world) (source : Registry name key value world error)
  (inserted, originalEnd : SystemState name key value world error)
  (rootStep : Transition {name} {key} {value} {world} {error} (MkSystemState {name} {key} {value} {world} {error} ambient source) inserted)
  (originalOpening : BeginStep {name} {key} {value} {world} {error} nameEq keyEq actor inserted originalEnd) where
  constructor MkSerialRootBeginCrossing
  0 crossingRootAbsentBefore : lookupFiber {name} {key} {value} {world} {error} @{nameEq} root source = Nothing
  0 crossingRootGuardBefore : provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq}
    (componentProvisions component) (bindings {key = name} {value = FiberAt name key value world error} source) = True
  crossingReader : Component key value world error
  crossingReaderParent : Parent name
  crossingReaderTable : OwnedTable key value (componentProvisions crossingReader)
  crossingSnapshot : View name (dependencies (componentDependencies crossingReader))
  0 crossingOwnerBefore : lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor source =
    Just (MkFiber {name} {key} {value} {world} {error} crossingReader crossingReaderParent False crossingReaderTable (Inactive Nothing))
  0 crossingOwnerInserted : lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry inserted) =
    Just (MkFiber {name} {key} {value} {world} {error} crossingReader crossingReaderParent False crossingReaderTable (Inactive Nothing))
  0 crossingResolveBefore : resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (dependencies (componentDependencies crossingReader)) source = Just crossingSnapshot
  0 crossingResolveInserted : resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (dependencies (componentDependencies crossingReader)) (registry inserted) = Just crossingSnapshot
  0 crossingCommittedReads : resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (dependencies (componentDependencies crossingReader)) crossingSnapshot (registry inserted) =
      resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
        (dependencies (componentDependencies crossingReader)) crossingSnapshot source
  0 crossingOnsetOriginal : MkSystemState {name} {key} {value} {world} {error} ambient (replaceBinding @{nameEq} {value = FiberAt name key value world error} actor
    (MkFiber {name} {key} {value} {world} {error} crossingReader crossingReaderParent False crossingReaderTable
      (Reloading (componentProgram crossingReader) id crossingSnapshot)) (registry inserted)) = originalEnd
  crossingEarlyOpening : BeginStep {name} {key} {value} {world} {error} nameEq keyEq actor (MkSystemState {name} {key} {value} {world} {error} ambient source)
    (MkSystemState {name} {key} {value} {world} {error} ambient (replaceBinding @{nameEq} {value = FiberAt name key value world error} actor
      (MkFiber {name} {key} {value} {world} {error} crossingReader crossingReaderParent False crossingReaderTable
        (Reloading (componentProgram crossingReader) id crossingSnapshot)) source))
  crossingRootApplication : CheckedEarlyApplication name key world error value nameEq keyEq
    (MkSystemState {name} {key} {value} {world} {error} ambient (replaceBinding @{nameEq} {value = FiberAt name key value world error} actor
      (MkFiber {name} {key} {value} {world} {error} crossingReader crossingReaderParent False crossingReaderTable
        (Reloading (componentProgram crossingReader) id crossingSnapshot)) source))
    (OInsert {name} {key} {value} {world} {error} root Root component) OInsertTag

||| The endpoint of an actual nonempty aligned source trace is WF, with no
||| premise about WF at the old Begin cut (or at the earlier trace start).
public export
0 nonemptyAlignedCutValid :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, middle, last : SystemState name key value world error} ->
  (edge : Transition first middle) -> (tail : Transitions middle last) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge tail) ->
  registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} last = True
nonemptyAlignedCutValid nameEq keyEq {first} {middle} _ tail
  (AlignedStep action tag checked _ aligned) =
    alignedTraceWellFormedEnd nameEq keyEq tail aligned
      (checkedActionTargetValid nameEq keyEq action first middle tag checked)

||| Match the original full OInsert payload on the actual reordered pair.
||| Both openings are internal; the owner label is not a trace comparison.
export
0 rootBeginCrossingExternal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, actor : name) ->
  (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  {inserted, originalEnd : SystemState name key value world error} ->
  (rootEdge : Transition (MkSystemState ambient source) inserted) ->
  (opening : BeginStep nameEq keyEq actor inserted originalEnd) ->
  transitionAction rootEdge = OInsert root Root component ->
  (crossing : SerialRootBeginCrossing name key world error value nameEq keyEq root actor component ambient source
    inserted originalEnd rootEdge opening) ->
  SameExternalOrchestration nameEq
    (MoreTransitions rootEdge (MoreTransitions (beginTransition opening) NoTransitions))
    (MoreTransitions (beginTransition (crossingEarlyOpening crossing))
      (MoreTransitions (framedRootNativeEdge nameEq keyEq root component (crossingRootApplication crossing)) NoTransitions))
rootBeginCrossingExternal nameEq keyEq root actor component ambient source rootEdge opening label crossing =
  SkipRightInternal (beginTransition (crossingEarlyOpening crossing)) _ (beginInternal (crossingEarlyOpening crossing))
    (MatchExternalInput (OInsert root Root component) rootEdge _ (RootInsertStep label)
      (framedRootNativeEdge nameEq keyEq root component (crossingRootApplication crossing)) NoTransitions (RootInsertStep Refl)
      label Refl (SkipLeftInternal (beginTransition opening) NoTransitions (beginInternal opening) SameExternalOrchestrationEnd))
  where
    0 beginInternal : {before, afterState : SystemState name key value world error} ->
      (native : BeginStep nameEq keyEq actor before afterState) ->
      RootOrchestrationStep nameEq (beginTransition native) -> Void
    beginInternal native (RootInsertStep eq) = case eq of Refl impossible
    beginInternal native (RootRetireStep _ _ _ eq) = case eq of Refl impossible
    beginInternal native (RootRemoveStep _ _ _ eq) = case eq of Refl impossible

||| Both locations belong to the same returned native execution. The early
||| opening is at the true leading cut; the literal root is one edge later.
export
0 crossingNativeLocations :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, actor : name) ->
  (component : Component key value world error) -> (ambient : world) ->
  (source : Registry name key value world error) ->
  {first, inserted, originalEnd : SystemState name key value world error} ->
  (leading : Transitions first (MkSystemState ambient source)) ->
  (rootEdge : Transition (MkSystemState ambient source) inserted) ->
  (opening : BeginStep nameEq keyEq actor inserted originalEnd) ->
  (crossing : SerialRootBeginCrossing name key world error value nameEq keyEq root actor component ambient source
    inserted originalEnd rootEdge opening) ->
  (early : LocatedActionOccurrence (LBegin actor)
    (appendTransitions leading (MoreTransitions (beginTransition (crossingEarlyOpening crossing))
      (MoreTransitions (framedRootNativeEdge nameEq keyEq root component (crossingRootApplication crossing)) NoTransitions))) **
   later : LocatedActionOccurrence (OInsert root Root component)
    (appendTransitions leading (MoreTransitions (beginTransition (crossingEarlyOpening crossing))
      (MoreTransitions (framedRootNativeEdge nameEq keyEq root component (crossingRootApplication crossing)) NoTransitions))) **
   (locatedActionOrdinal early = transitionCount leading,
    locatedActionOrdinal later = transitionCount (appendTransitions leading
      (MoreTransitions (beginTransition (crossingEarlyOpening crossing)) NoTransitions))))
crossingNativeLocations nameEq keyEq root actor component ambient source leading rootEdge opening crossing =
  (MkLocatedActionOccurrence _ _ leading (beginTransition (crossingEarlyOpening crossing))
    (MoreTransitions (framedRootNativeEdge nameEq keyEq root component (crossingRootApplication crossing)) NoTransitions) Refl Refl **
   MkLocatedActionOccurrence _ _ (appendTransitions leading
      (MoreTransitions (beginTransition (crossingEarlyOpening crossing)) NoTransitions))
    (framedRootNativeEdge nameEq keyEq root component (crossingRootApplication crossing)) NoTransitions Refl
    (appendTransitionsAssociative leading (MoreTransitions (beginTransition (crossingEarlyOpening crossing)) NoTransitions)
      (MoreTransitions (framedRootNativeEdge nameEq keyEq root component (crossingRootApplication crossing)) NoTransitions)) ** (Refl, Refl))
