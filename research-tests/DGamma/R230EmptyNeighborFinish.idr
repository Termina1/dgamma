module DGamma.R230EmptyNeighborFinish

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4ProgressPotential
import DGamma.CP4ProgressReliance
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP4DeletionSelectedForeignLifecycleCore
import DGamma.CP5O19ActivationResolutionSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R227AttachedRootFrame
import DGamma.R228RootRemoveAlgebra
import DGamma.R230SerialRootBegin
import DGamma.R230TypedFreshBegin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Both Inactive and Reloading are absent as providers. Replacing the
||| actual present owner preserves the full target resolver of every reader.
public export
0 reloadKeepsResolver :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) ->
  (actor : name) -> (reader : Component key value world error) -> (parent : Parent name) ->
  (table : OwnedTable key value (componentProvisions reader)) ->
  (view : View name (dependencies (componentDependencies reader))) ->
  (source : Registry name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor source =
    Just (MkFiber reader parent False table (Inactive Nothing)) ->
  resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps
    (replaceBinding @{nameEq} actor
      (MkFiber reader parent False table (Reloading (componentProgram reader) id view)) source) =
  resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps source
reloadKeepsResolver nameEq keyEq [] actor reader parent table view source found = Refl
reloadKeepsResolver {name} {key} {world} {error} {value} nameEq keyEq (k :: ks) actor reader parent table view
  (MkCoeffectContext entries unique) found =
    o19ResolveHeadObserved nameEq keyEq k ks
      (replaceBinding @{nameEq} actor
        (MkFiber reader parent False table (Reloading (componentProgram reader) id view)) (MkCoeffectContext entries unique))
      (MkCoeffectContext entries unique)
      (providerOf {name} {key} {value} {world} {error} @{nameEq} @{keyEq} k (MkCoeffectContext entries unique))
      (o19ProviderReplaceEntries nameEq keyEq k actor
        (MkFiber reader parent False table (Reloading (componentProgram reader) id view)) entries Refl
        (\other, member => rewrite justInjective (trans (sym (lookupEntryFromElem nameEq entries unique member)) found) in Refl))
      Refl (reloadKeepsResolver nameEq keyEq ks actor reader parent table view (MkCoeffectContext entries unique) found)

||| The actual local update leaves its exact new row installed.
public export
0 emptyNeighborReplacementFound :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (actor : name) ->
  (old, next : Fiber name key value world error) -> (source : Registry name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor source = Just old ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (replaceBinding @{nameEq} actor next source) = Just next
emptyNeighborReplacementFound nameEq actor old next (MkCoeffectContext entries unique) found =
  lookupReplaceEntries @{nameEq} actor old next entries found

||| Exact empty-program LFinish branch. A resolved target is necessary:
||| a stale target would take Divert even on the empty program.
public export
0 finishEmptyRawFromSnapshot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (ambient : world) -> (opened : Registry name key value world error) ->
  (reader : Component key value world error) -> (parent : Parent name) ->
  (table : OwnedTable key value (componentProvisions reader)) ->
  (view : View name (dependencies (componentDependencies reader))) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor opened =
    Just (MkFiber reader parent False table (Reloading [] id view)) ->
  resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (dependencies (componentDependencies reader)) opened = Just view ->
  applyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient opened) =
    Just (LFinishTag, MkSystemState ambient (replaceBinding @{nameEq} actor
      (MkFiber reader parent False table (Active id view)) opened))
finishEmptyRawFromSnapshot nameEq keyEq actor ambient opened reader parent table view found resolved =
  rewrite found in rewrite resolved in
    rewrite trans (viewEqSameNameList nameEq view view) (sameNameListReflexive nameEq (DGamma.Calculus.viewProviders view)) in Refl

||| From a native Begin on the earlier branch, derive native Finish with
||| the exact active row. No subsequent evaluator success is input here.
public export
0 finishAfterObservedSnapshot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  (reader : Component key value world error) -> (parent : Parent name) ->
  (table : OwnedTable key value (componentProvisions reader)) ->
  (view : View name (dependencies (componentDependencies reader))) ->
  componentProgram reader = [] ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor source =
    Just (MkFiber {name} {key} {value} {world} {error} reader parent False table (Inactive Nothing)) ->
  resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (dependencies (componentDependencies reader)) source = Just view ->
  (opening : BeginStep {name} {key} {value} {world} {error} nameEq keyEq actor (MkSystemState {name} {key} {value} {world} {error} ambient source)
    (MkSystemState {name} {key} {value} {world} {error} ambient (replaceBinding @{nameEq} {value = FiberAt name key value world error} actor
      (MkFiber {name} {key} {value} {world} {error} reader parent False table (Reloading (componentProgram reader) id view)) source))) ->
  checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LAdvance actor)
    (MkSystemState {name} {key} {value} {world} {error} ambient (replaceBinding @{nameEq} {value = FiberAt name key value world error} actor
      (MkFiber {name} {key} {value} {world} {error} reader parent False table (Reloading (componentProgram reader) id view)) source)) =
    Just (LFinishTag, MkSystemState {name} {key} {value} {world} {error} ambient (replaceBinding @{nameEq} {value = FiberAt name key value world error} actor
      (MkFiber {name} {key} {value} {world} {error} reader parent False table (Active id view)) (replaceBinding @{nameEq} {value = FiberAt name key value world error} actor
        (MkFiber {name} {key} {value} {world} {error} reader parent False table (Reloading (componentProgram reader) id view)) source)))
finishAfterObservedSnapshot {name} {key} {world} {error} {value} nameEq keyEq actor ambient source reader parent table view empty found resolved opening =
  checkRawAtExactEndpoint nameEq keyEq (LAdvance actor) LFinishTag
    (MkSystemState {name} {key} {value} {world} {error} ambient opened)
    (MkSystemState {name} {key} {value} {world} {error} ambient (replaceBinding @{nameEq} {value = FiberAt name key value world error} actor (MkFiber {name} {key} {value} {world} {error} reader parent False table (Active id view)) opened))
    (checkedActionTargetValid nameEq keyEq (LBegin actor) (MkSystemState {name} {key} {value} {world} {error} ambient source)
      (MkSystemState {name} {key} {value} {world} {error} ambient opened) LBeginTag (beginEquation opening))
    (finishEmptyRawFromSnapshot nameEq keyEq actor ambient opened reader parent table view
      (replace {p = \program => lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor opened =
        Just (MkFiber {name} {key} {value} {world} {error} reader parent False table (Reloading program id view))} empty
        (emptyNeighborReplacementFound nameEq actor (MkFiber {name} {key} {value} {world} {error} reader parent False table (Inactive Nothing))
          (MkFiber {name} {key} {value} {world} {error} reader parent False table (Reloading (componentProgram reader) id view)) source found))
      (trans (reloadKeepsResolver nameEq keyEq (dependencies (componentDependencies reader))
        actor reader parent table view source found) resolved))
  where
    0 opened : Registry name key value world error
    opened = replaceBinding @{nameEq} {value = FiberAt name key value world error} actor (MkFiber {name} {key} {value} {world} {error} reader parent False table (Reloading (componentProgram reader) id view)) source

||| The opened registry is the exact Begin evaluator update used by N.
public export
neighborOpenRegistry :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (actor : name) ->
  (reader : Component key value world error) -> (parent : Parent name) ->
  OwnedTable key value (componentProvisions reader) -> View name (dependencies (componentDependencies reader)) ->
  Registry name key value world error -> Registry name key value world error
neighborOpenRegistry nameEq actor reader parent table view source = replaceBinding @{nameEq} actor
  (MkFiber reader parent False table (Reloading (componentProgram reader) id view)) source

||| The active endpoint of the empty Finish after that exact native Begin.
public export
neighborFinishRegistry :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (actor : name) ->
  (reader : Component key value world error) -> (parent : Parent name) ->
  OwnedTable key value (componentProvisions reader) -> View name (dependencies (componentDependencies reader)) ->
  Registry name key value world error -> Registry name key value world error
neighborFinishRegistry nameEq actor reader parent table view source = replaceBinding @{nameEq} actor
  (MkFiber reader parent False table (Active id view))
  (neighborOpenRegistry nameEq actor reader parent table view source)

||| Native earlier whole neighboring block followed by the same root.
||| The original Begin and actual Finish remain literal indices.
public export
record EmptyNeighborRun
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  (root, actor : name) (component : Component key value world error)
  (ambient : world) (source : Registry name key value world error)
  (inserted, originalEnd, originalFinished : SystemState name key value world error)
  (rootEdge : Transition {name} {key} {value} {world} {error} (MkSystemState {name} {key} {value} {world} {error} ambient source) inserted)
  (opening : BeginStep {name} {key} {value} {world} {error} nameEq keyEq actor inserted originalEnd)
  (crossing : SerialRootBeginCrossing name key world error value nameEq keyEq root actor component ambient source inserted originalEnd rootEdge opening)
  (0 originalFinish : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LAdvance actor) originalEnd = Just (LFinishTag, originalFinished)) where
  constructor MkEmptyNeighborRun
  completedFinish : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState {name} {key} {value} {world} {error} ambient (neighborOpenRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source)) = Just (LFinishTag, (MkSystemState {name} {key} {value} {world} {error} ambient (neighborFinishRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source)))
  movedRootAfterFinish : CheckedEarlyApplication name key world error value nameEq keyEq (MkSystemState {name} {key} {value} {world} {error} ambient (neighborFinishRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source)) (OInsert {name} {key} {value} {world} {error} root Root component) OInsertTag
  0 completedNeighborInstalledAtOpen : installedAt {name} {key} {value} {world} {error} @{nameEq} actor (MkSystemState {name} {key} {value} {world} {error} ambient (neighborOpenRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source)) = True
  0 completedNeighborInstalledAtFinish : installedAt {name} {key} {value} {world} {error} @{nameEq} actor (MkSystemState {name} {key} {value} {world} {error} ambient (neighborFinishRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source)) = True
  0 completedNeighborActiveAtFinal : supportedActiveAt @{nameEq} actor (earlyApplicationFinal movedRootAfterFinish) = True

||| Produce checked Finish and re-license the literal root on the actual
||| finished cut. Both new registrations' guards come from the old root.
export
0 emptyNeighborCompleteNative :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, actor : name) ->
  (component : Component key value world error) -> (ambient : world) -> (source : Registry name key value world error) ->
  {inserted, originalEnd, originalFinished : SystemState name key value world error} ->
  (rootEdge : Transition {name} {key} {value} {world} {error} (MkSystemState {name} {key} {value} {world} {error} ambient source) inserted) ->
  (opening : BeginStep {name} {key} {value} {world} {error} nameEq keyEq actor inserted originalEnd) ->
  (crossing : SerialRootBeginCrossing name key world error value nameEq keyEq root actor component ambient source inserted originalEnd rootEdge opening) ->
  (originalFinish : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LAdvance actor) originalEnd = Just (LFinishTag, originalFinished)) ->
  Not (actor = root) -> componentProgram (crossingReader crossing) = [] ->
  EmptyNeighborRun name key world error value nameEq keyEq root actor component ambient source inserted originalEnd originalFinished rootEdge opening crossing originalFinish
emptyNeighborCompleteNative {name} {key} {world} {error} {value} nameEq keyEq root actor component ambient source
  rootEdge opening crossing originalFinish foreignRoot empty =
  pack (license (trans (lookupReplaceOther @{nameEq} root actor (\e => foreignRoot (sym e)) active opened) absentOpened)
    (beginRootGuardAfterSnapshot nameEq keyEq (componentProvisions component) actor reloading active opened reloadFound Refl guardOpened)
    (checkedActionTargetValid nameEq keyEq (LAdvance actor) (MkSystemState ambient opened) (MkSystemState ambient finished) LFinishTag finishChecked))
  where
    0 old : Fiber name key value world error
    old = MkFiber (crossingReader crossing) (crossingReaderParent crossing) False (crossingReaderTable crossing) (Inactive Nothing)
    0 reloading : Fiber name key value world error
    reloading = MkFiber (crossingReader crossing) (crossingReaderParent crossing) False (crossingReaderTable crossing)
      (Reloading (componentProgram (crossingReader crossing)) id (crossingSnapshot crossing))
    0 active : Fiber name key value world error
    active = MkFiber (crossingReader crossing) (crossingReaderParent crossing) False (crossingReaderTable crossing) (Active id (crossingSnapshot crossing))
    0 opened : Registry name key value world error
    opened = (neighborOpenRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source)
    0 finished : Registry name key value world error
    finished = (neighborFinishRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source)
    0 reloadFound : lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor opened = Just reloading
    reloadFound = emptyNeighborReplacementFound nameEq actor old reloading source (crossingOwnerBefore crossing)
    0 activeFound : lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor finished = Just active
    activeFound = emptyNeighborReplacementFound nameEq actor reloading active opened reloadFound
    0 absentOpened : lookupFiber {name} {key} {value} {world} {error} @{nameEq} root opened = Nothing
    absentOpened = trans (lookupReplaceOther @{nameEq} root actor (\e => foreignRoot (sym e)) reloading source) (crossingRootAbsentBefore crossing)
    0 guardOpened : provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} (componentProvisions component) (bindings opened) = True
    guardOpened = beginRootGuardAfterSnapshot nameEq keyEq (componentProvisions component) actor old reloading source
      (crossingOwnerBefore crossing) Refl (crossingRootGuardBefore crossing)
    0 finishChecked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient opened) =
      Just (LFinishTag, MkSystemState ambient finished)
    finishChecked = finishAfterObservedSnapshot nameEq keyEq actor ambient source
      (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) empty
      (crossingOwnerBefore crossing) (crossingResolveBefore crossing) (crossingEarlyOpening crossing)
    0 license : (absent : lookupFiber {name} {key} {value} {world} {error} @{nameEq} root finished = Nothing) ->
      (guard : provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} (componentProvisions component) (bindings finished) = True) ->
      registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (MkSystemState ambient finished) = True ->
      CheckedEarlyApplication name key world error value nameEq keyEq (MkSystemState ambient finished) (OInsert root Root component) OInsertTag
    license absent guard valid =
      case DGamma.CP4DeletionSelectedForeignOrchestration.setFreshFromAbsent nameEq root (freshFiber component Root) finished absent of
        (applied ** succeeded) => MkCheckedEarlyApplication (MkSystemState ambient (coeffectAfter applied))
          (checkRawAtExactEndpoint nameEq keyEq (OInsert root Root component) OInsertTag
            (MkSystemState ambient finished) (MkSystemState ambient (coeffectAfter applied)) valid
            (rewrite guard in rewrite succeeded in Refl))
    0 pack : (native : CheckedEarlyApplication name key world error value nameEq keyEq
      (MkSystemState ambient finished) (OInsert root Root component) OInsertTag) -> EmptyNeighborRun name key world error value nameEq keyEq root actor component ambient source inserted originalEnd originalFinished rootEdge opening crossing originalFinish
    pack native = MkEmptyNeighborRun finishChecked native
      (installedAtFound nameEq actor (MkSystemState ambient opened) reloading reloadFound)
      (installedAtFound nameEq actor (MkSystemState ambient finished) active activeFound)
      (stillActive (earlyApplicationFinal native) (foreignInsertPlanView nameEq keyEq root Root component ambient finished OInsertTag
        (earlyApplicationFinal native) (checkedActionProjects nameEq keyEq (OInsert root Root component) (MkSystemState ambient finished)
          (earlyApplicationFinal native) OInsertTag (earlyApplicationChecked native))))
      where
        0 stillActive : (afterState : SystemState name key value world error) ->
          ForeignInsertPlanView name key world error value nameEq keyEq root Root component ambient finished OInsertTag afterState ->
          supportedActiveAt @{nameEq} actor afterState = True
        stillActive _ (MkForeignInsertPlanView absent _) =
          rewrite trans (lookupInsertOther @{nameEq} actor root foreignRoot (freshFiber component Root) finished absent) activeFound in Refl
