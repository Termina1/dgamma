module DGamma.L2R20DependentLifecycle

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4ProgressPotential
import DGamma.CP4RuntimeBindings
import DGamma.CP5L2R1ChildRelocation
import DGamma.L2R14ActionShapes
import DGamma.L2R15OperationSnapshots
import DGamma.L2R18LifecycleShapes
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Decode the actual native checked insertion, rather than assuming a
||| related registry. Fresh Inactive registration preserves BOTH target
||| resolution and values at the given committed view, even when nonempty.
export
0 checkedInsertKeepsDependencies : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (inserted : name) -> (parent : Parent name) ->
  (component : Component key value world error) -> (deps : List key) -> (view : View name deps) ->
  (source, target : SystemState name key value world error) ->
  (0 actual : checkedApplyAction @{nameEq} @{keyEq} (OInsert inserted parent component) source = Just (OInsertTag, target)) ->
  (resolveView @{nameEq} @{keyEq} {value} {world} {error} deps (registry target) = resolveView @{nameEq} @{keyEq} {value} {world} {error} deps (registry source),
   resolveCommittedValues @{nameEq} @{keyEq} {value} {world} {error} deps view (registry target) = resolveCommittedValues @{nameEq} @{keyEq} {value} {world} {error} deps view (registry source))
checkedInsertKeepsDependencies {value} {world} {error} nameEq keyEq inserted parent component deps view
  (MkSystemState ambient fibers) target actual =
  case foreignInsertPlanView nameEq keyEq inserted parent component ambient fibers OInsertTag target
    (checkedActionProjects nameEq keyEq (OInsert inserted parent component) (MkSystemState ambient fibers) target OInsertTag actual) of
    MkForeignInsertPlanView absent guards =>
      (resolveViewInactiveInsert {value} {world} {error} nameEq keyEq deps inserted component parent fibers absent,
       resolveCommittedValuesInactiveInsert {value} {world} {error} nameEq keyEq deps view inserted component parent fibers absent)

||| Native Begin replaces a non-provider by a non-provider. Prove the
||| exact provider search invariant at every key, without assuming the
||| subject has an empty dependency list or that the registry is empty.
export
0 providerInInactiveReplacement : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (wanted : key) -> (actor : name) ->
  (old, next : Fiber name key value world error) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  (0 present : lookupEntries @{nameEq} actor entries = Just old) ->
  (0 beforeInactive : isActive (fiberLifecycle old) = False) ->
  (0 afterInactive : isActive (fiberLifecycle next) = False) ->
  providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted (replaceEntries @{nameEq} actor next entries) =
  providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted entries
providerInInactiveReplacement nameEq keyEq wanted actor old next [] present beforeInactive afterInactive =
  absurd (nothingIsNotJust present)
providerInInactiveReplacement {name} {key} {world} {error} {value}
  nameEq keyEq wanted actor old next (Bind current headFiber :: rest) present beforeInactive afterInactive =
  observe actor current headFiber rest present (decEq @{nameEq} actor current) Refl
    (\found => providerInInactiveReplacement nameEq keyEq wanted actor old next rest found beforeInactive afterInactive)
  where
    0 observe : (selected, current : name) -> (headFiber : Fiber name key value world error) ->
      (rest : List (Binding name (FiberAt name key value world error))) ->
      (0 present : lookupEntries @{nameEq} selected (Bind current headFiber :: rest) = Just old) ->
      (decision : Dec (selected = current)) -> (0 exact : decEq @{nameEq} selected current = decision) ->
      (0 recursive : (0 found : lookupEntries @{nameEq} selected rest = Just old) ->
        providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted (replaceEntries @{nameEq} selected next rest) =
        providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted rest) ->
      providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted (replaceEntries @{nameEq} selected next (Bind current headFiber :: rest)) =
      providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted (Bind current headFiber :: rest)
    observe selected _ headFiber rest present (Yes Refl) exact recursive =
      rewrite exact in rewrite afterInactive in rewrite headInactive in Refl
      where
        0 headMatches : headFiber = old
        headMatches = justInjective (trans (sym observedHead) present)
          where
            0 observedHead : lookupEntries @{nameEq} selected (Bind selected headFiber :: rest) = Just headFiber
            observedHead = rewrite exact in Refl
        0 headInactive : isActive (fiberLifecycle headFiber) = False
        headInactive = trans (cong (\fiber => isActive (fiberLifecycle fiber)) headMatches) beforeInactive
    observe selected current headFiber rest present (No different) exact recursive =
      rewrite exact in headGuard (isActive (fiberLifecycle headFiber) && memberKey @{keyEq} wanted (ownedValues (fiberTable headFiber))) Refl
      where
        0 skippedLookup : lookupEntries @{nameEq} selected (Bind current headFiber :: rest) = lookupEntries @{nameEq} selected rest
        skippedLookup = rewrite exact in Refl
        0 headGuard : (seen : Bool) ->
          (0 observed : (isActive (fiberLifecycle headFiber) && memberKey @{keyEq} wanted (ownedValues (fiberTable headFiber))) = seen) ->
          providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted (Bind current headFiber :: replaceEntries @{nameEq} selected next rest) =
          providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted (Bind current headFiber :: rest)
        headGuard True observed = rewrite observed in Refl
        headGuard False observed = rewrite observed in recursive (trans (sym skippedLookup) present)

||| Fold the authentic provider invariant through the whole dependent View.
||| This is the Finish-source resolution bridge needed after Begin; it does
||| not posit that the earlier captured view happens to remain valid.
export
0 resolveViewInactiveReplacement : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) -> (actor : name) ->
  (old, next : Fiber name key value world error) -> (fibers : Registry name key value world error) ->
  (0 present : lookupFiber @{nameEq} actor fibers = Just old) ->
  (0 beforeInactive : isActive (fiberLifecycle old) = False) ->
  (0 afterInactive : isActive (fiberLifecycle next) = False) ->
  resolveView @{nameEq} @{keyEq} {value} {world} {error} deps (replaceBinding @{nameEq} actor next fibers) =
  resolveView @{nameEq} @{keyEq} {value} {world} {error} deps fibers
resolveViewInactiveReplacement {name} {key} {world} {error} {value}
  nameEq keyEq deps actor old next fibers present beforeInactive afterInactive = scan deps
  where
    0 providerFrame : (wanted : key) ->
      providerOf @{nameEq} @{keyEq} {value} {world} {error} wanted (replaceBinding @{nameEq} actor next fibers) =
      providerOf @{nameEq} @{keyEq} {value} {world} {error} wanted fibers
    providerFrame wanted = trans (cong (providerIn @{nameEq} @{keyEq} {value} {world} {error} wanted)
      (replaceBindingRuntimeBindings nameEq actor next fibers))
      (providerInInactiveReplacement nameEq keyEq wanted actor old next (bindings fibers)
        (lookupFiberEntries nameEq actor old fibers present) beforeInactive afterInactive)
    0 atProvider : (wanted : key) -> (tail : List key) -> (seen : Maybe name) ->
      (0 observed : providerOf @{nameEq} @{keyEq} {value} {world} {error} wanted fibers = seen) ->
      (0 tailView : resolveView @{nameEq} @{keyEq} {value} {world} {error} tail (replaceBinding @{nameEq} actor next fibers) =
        resolveView @{nameEq} @{keyEq} {value} {world} {error} tail fibers) ->
      resolveView @{nameEq} @{keyEq} {value} {world} {error} (wanted :: tail) (replaceBinding @{nameEq} actor next fibers) =
      resolveView @{nameEq} @{keyEq} {value} {world} {error} (wanted :: tail) fibers
    atProvider wanted tail Nothing observed tailView = rewrite providerFrame wanted in rewrite observed in Refl
    atProvider wanted tail (Just supplier) observed tailView =
      rewrite providerFrame wanted in rewrite observed in cong (map (ProviderView supplier)) tailView
    0 scan : (selected : List key) ->
      resolveView @{nameEq} @{keyEq} {value} {world} {error} selected (replaceBinding @{nameEq} actor next fibers) =
      resolveView @{nameEq} @{keyEq} {value} {world} {error} selected fibers
    scan [] = Refl
    scan (wanted :: tail) = atProvider wanted tail (providerOf @{nameEq} @{keyEq} {value} {world} {error} wanted fibers) Refl (scan tail)

||| Shared lifecycle payloads for a component with arbitrary declared
||| dependencies/provisions, but an empty program and fresh inactive input.
||| The view is truly dependent on the full declared dependency list.
public export
viewLifecyclePayload : {name, key, world, error : Type} -> {value : key -> Type} ->
  (deps, provision : CoeffectSpec key) -> (parent : Parent name) ->
  View name (dependencies deps) -> Bool -> Fiber name key value world error
viewLifecyclePayload deps provision parent view False =
  setFiberLifecycle (freshFiber (MkComponent deps provision []) parent) (Reloading [] id view)
viewLifecyclePayload deps provision parent view True =
  setFiberLifecycle (setFiberLifecycle (freshFiber (MkComponent deps provision []) parent) (Reloading [] id view)) (Active id view)

||| Derive the actual checked Finish target guard on the Begin replacement
||| of a fresh actor. The view can have any dependency length, and the same
||| providers persist because neither Begin endpoint can supply values.
export
0 beginRetainsTargetView : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (parent : Parent name) ->
  (deps, provision : CoeffectSpec key) -> (view : View name (dependencies deps)) ->
  (fibers : Registry name key value world error) ->
  (0 actual : lookupFiber @{nameEq} {value} {world} {error} actor fibers = Just (freshFiber (MkComponent deps provision []) parent)) ->
  (0 resolved : resolveView @{nameEq} @{keyEq} {value} {world} {error} (dependencies deps) fibers = Just view) ->
  targetMatches @{nameEq}
    (targetFiber @{nameEq} @{keyEq} {value} {world} {error} (viewLifecyclePayload {value} {world} {error} deps provision parent view False)
      (replaceBinding @{nameEq} actor (viewLifecyclePayload {value} {world} {error} deps provision parent view False) fibers)) view = True
beginRetainsTargetView {value} {world} {error} nameEq keyEq actor parent deps provision view fibers actual resolved =
  rewrite trans (resolveViewInactiveReplacement nameEq keyEq (dependencies deps) actor
    (freshFiber (MkComponent deps provision []) parent) (viewLifecyclePayload {value} {world} {error} deps provision parent view False)
    fibers actual Refl Refl) resolved in
  trans (viewEqSameNameList nameEq view view) (sameNameListReflexive nameEq (DGamma.Calculus.viewProviders view))

||| Native Begin and Finish shapes owned at their actual source cuts.
||| Both table replacements use the same dependent captured View parameter.
public export
record EmptyViewLeg (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (actor : name) (parent : Parent name)
  (deps, provision : CoeffectSpec key) (view : View name (dependencies deps))
  (source : SystemState name key value world error) where
  constructor MkEmptyViewLeg
  begunShape : NativeActionShape name key world error value nameEq keyEq (LBegin actor) source LBeginTag
    (MkRuntimeSnapshot (worldState source) (replaceEntries @{nameEq} actor
      (viewLifecyclePayload {value} {world} {error} deps provision parent view False) (bindings (registry source))))
  finishedShape : NativeActionShape name key world error value nameEq keyEq (LAdvance actor) (shapeTarget begunShape) LFinishTag
    (MkRuntimeSnapshot (worldState (shapeTarget begunShape)) (replaceEntries @{nameEq} actor
      (viewLifecyclePayload {value} {world} {error} deps provision parent view True) (bindings (registry (shapeTarget begunShape)))))
  0 begunViewInstalled : lookupFiber @{nameEq} actor (registry (shapeTarget begunShape)) =
    Just (viewLifecyclePayload {value} {world} {error} deps provision parent view False)
  0 finishedViewInstalled : lookupFiber @{nameEq} actor (registry (shapeTarget finishedShape)) =
    Just (viewLifecyclePayload {value} {world} {error} deps provision parent view True)

||| Produce BOTH checked lifecycle edges and raw replacement shapes from
||| source-native lookup, validity and resolution only. The Finish-source
||| lookup and target-matches Boolean are consequences of the actual Begin.
export
0 loadEmptyProgramAtView : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (parent : Parent name) ->
  (deps, provision : CoeffectSpec key) -> (view : View name (dependencies deps)) ->
  (source : SystemState name key value world error) ->
  (0 actual : lookupFiber @{nameEq} {value} {world} {error} actor (registry source) = Just (freshFiber (MkComponent deps provision []) parent)) ->
  (0 valid : registryWellFormed @{nameEq} @{keyEq} source = True) ->
  (0 resolves : resolveView @{nameEq} @{keyEq} {value} {world} {error} (dependencies deps) (registry source) = Just view) ->
  EmptyViewLeg name key world error value nameEq keyEq actor parent deps provision view source
loadEmptyProgramAtView {name} {key} {world} {error} {value} nameEq keyEq actor parent deps provision view source actual valid resolves =
  MkEmptyViewLeg
    (MkNativeActionShape begun beginChecked
      (nativeReplaceSnapshot nameEq actor begunPayload (worldState source) (registry source)))
    (MkNativeActionShape finished finishChecked
      (nativeReplaceSnapshot nameEq actor finishedPayload (worldState begun) (registry begun)))
    begunFound (replacementLookup (registry begun) begunPayload finishedPayload begunFound)
  where
    baseFiber : Fiber name key value world error
    baseFiber = freshFiber (MkComponent deps provision []) parent
    begunPayload : Fiber name key value world error
    begunPayload = viewLifecyclePayload deps provision parent view False
    finishedPayload : Fiber name key value world error
    finishedPayload = viewLifecyclePayload deps provision parent view True
    begun : SystemState name key value world error
    begun = MkSystemState (worldState source) (replaceBinding @{nameEq} actor begunPayload (registry source))
    finished : SystemState name key value world error
    finished = MkSystemState (worldState begun) (replaceBinding @{nameEq} actor finishedPayload (registry begun))
    0 replacementLookup : (fibers : Registry name key value world error) -> (old, next : Fiber name key value world error) ->
      (0 found : lookupFiber @{nameEq} {value} {world} {error} actor fibers = Just old) -> lookupFiber @{nameEq} {value} {world} {error} actor (replaceBinding @{nameEq} actor next fibers) = Just next
    replacementLookup (MkCoeffectContext entries unique) old next found = lookupReplaceEntries @{nameEq} actor old next entries found
    0 begunFound : lookupFiber @{nameEq} {value} {world} {error} actor (registry begun) = Just begunPayload
    begunFound = replacementLookup (registry source) baseFiber begunPayload actual
    0 beginChecked : checkedApplyAction @{nameEq} @{keyEq} (LBegin actor) source = Just (LBeginTag, begun)
    beginChecked = checkedFromRaw nameEq keyEq (LBegin actor) source begun LBeginTag valid
      (nativeBeginRawAtFound nameEq keyEq actor source baseFiber view actual Refl resolves)
    0 finishChecked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) begun = Just (LFinishTag, finished)
    finishChecked = checkedFromRaw nameEq keyEq (LAdvance actor) begun finished LFinishTag
      (checkedActionTargetValid nameEq keyEq (LBegin actor) source begun LBeginTag beginChecked)
      (nativeEmptyFinishRawAtFound nameEq keyEq actor begun begunPayload id view begunFound Refl
        (beginRetainsTargetView nameEq keyEq actor parent deps provision view (registry source) actual resolves))

||| Two native lifecycle legs, before and after the same authentic foreign
||| insertion. Shared dependent payloads, the resolved values and the
||| foreign registration lookup are explicit, not inferred from labels.
public export
record DependentLifecycleInsertPair (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (inserted, actor : name)
  (insertParent, actorParent : Parent name) (foreignComponent : Component key value world error)
  (deps, provision : CoeffectSpec key) (view : View name (dependencies deps))
  (oldSource, newSource : SystemState name key value world error) where
  constructor MkDependentLifecycleInsertPair
  0 authenticForeignInsert : checkedApplyAction @{nameEq} @{keyEq} (OInsert inserted insertParent foreignComponent) oldSource = Just (OInsertTag, newSource)
  oldViewLeg : EmptyViewLeg name key world error value nameEq keyEq actor actorParent deps provision view oldSource
  newViewLeg : EmptyViewLeg name key world error value nameEq keyEq actor actorParent deps provision view newSource
  0 committedValuesAgree : resolveCommittedValues @{nameEq} @{keyEq} {value} {world} {error} (dependencies deps) view (registry newSource) =
    resolveCommittedValues @{nameEq} @{keyEq} {value} {world} {error} (dependencies deps) view (registry oldSource)
  0 foreignLookupAfterLoad : lookupFiber {name} {key} {value} {world} {error} @{nameEq} inserted (registry (shapeTarget (finishedShape newViewLeg))) =
    lookupFiber {name} {key} {value} {world} {error} @{nameEq} inserted (registry newSource)
  0 finishedWorldsAgree : worldState (shapeTarget (finishedShape oldViewLeg)) = worldState (shapeTarget (finishedShape newViewLeg))

||| Produce the two native Begin/Finish pairs from ONE resolved old view and
||| actual checked foreign insertion. Both Finish guards are derived, not
||| supplied. The inserted fiber is preserved by the new lifecycle pair.
export
0 loadViewAcrossCheckedInsert : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (inserted, actor : name) ->
  (insertParent, actorParent : Parent name) -> (foreignComponent : Component key value world error) ->
  (deps, provision : CoeffectSpec key) -> (view : View name (dependencies deps)) ->
  (before, afterState : SystemState name key value world error) ->
  (0 beforeValid : registryWellFormed @{nameEq} @{keyEq} before = True) ->
  (0 distinct : Not (actor = inserted)) ->
  (0 installed : lookupFiber @{nameEq} {value} {world} {error} actor (registry before) =
    Just (freshFiber (MkComponent deps provision []) actorParent)) ->
  (0 resolved : resolveView @{nameEq} @{keyEq} {value} {world} {error} (dependencies deps) (registry before) = Just view) ->
  (0 insertedChecked : checkedApplyAction @{nameEq} @{keyEq}
    (OInsert inserted insertParent foreignComponent) before = Just (OInsertTag, afterState)) ->
  DependentLifecycleInsertPair name key world error value nameEq keyEq inserted actor insertParent actorParent
    foreignComponent deps provision view before afterState
loadViewAcrossCheckedInsert {name} {key} {world} {error} {value} nameEq keyEq inserted actor
  insertParent actorParent foreignComponent deps provision view before afterState beforeValid distinct installed resolved insertedChecked =
  case checkedInsertKeepsDependencies nameEq keyEq inserted insertParent foreignComponent (dependencies deps) view
    before afterState insertedChecked of
    (sameTarget, sameValues) => assemble
      (loadEmptyProgramAtView nameEq keyEq actor actorParent deps provision view before installed beforeValid resolved)
      (loadEmptyProgramAtView nameEq keyEq actor actorParent deps provision view afterState
        (trans (childForeignLookupFrame nameEq keyEq actor (OInsert inserted insertParent foreignComponent) OInsertTag insertedChecked distinct) installed)
        (checkedActionTargetValid nameEq keyEq (OInsert inserted insertParent foreignComponent) before afterState OInsertTag insertedChecked)
        (trans sameTarget resolved)) sameValues
  where
    0 insertionWorld : (old, new : SystemState name key value world error) ->
      (0 check : checkedApplyAction @{nameEq} @{keyEq} (OInsert inserted insertParent foreignComponent) old = Just (OInsertTag, new)) ->
      worldState new = worldState old
    insertionWorld (MkSystemState ambient entries) new check =
      case foreignInsertPlanView nameEq keyEq inserted insertParent foreignComponent ambient entries OInsertTag new
        (checkedActionProjects nameEq keyEq (OInsert inserted insertParent foreignComponent) (MkSystemState ambient entries) new OInsertTag check) of
        MkForeignInsertPlanView absent guards => Refl
    0 legWorld : {source : SystemState name key value world error} ->
      (leg : EmptyViewLeg name key world error value nameEq keyEq actor actorParent deps provision view source) ->
      worldState (shapeTarget (finishedShape leg)) = worldState source
    legWorld leg = trans (cong snapshotWorld (shapeSnapshot (finishedShape leg))) (cong snapshotWorld (shapeSnapshot (begunShape leg)))
    0 assemble :
      (old : EmptyViewLeg name key world error value nameEq keyEq actor actorParent deps provision view before) ->
      (new : EmptyViewLeg name key world error value nameEq keyEq actor actorParent deps provision view afterState) ->
      (0 values : resolveCommittedValues @{nameEq} @{keyEq} {value} {world} {error} (dependencies deps) view (registry afterState) =
        resolveCommittedValues @{nameEq} @{keyEq} {value} {world} {error} (dependencies deps) view (registry before)) ->
      DependentLifecycleInsertPair name key world error value nameEq keyEq inserted actor insertParent actorParent
        foreignComponent deps provision view before afterState
    assemble old new values = MkDependentLifecycleInsertPair insertedChecked old new values
      (trans (childForeignLookupFrame nameEq keyEq inserted (LAdvance actor) LFinishTag (shapeChecked (finishedShape new))
        (\same => distinct (sym same)))
        (childForeignLookupFrame nameEq keyEq inserted (LBegin actor) LBeginTag (shapeChecked (begunShape new))
          (\same => distinct (sym same))))
      (trans (legWorld old) (trans (sym (insertionWorld before afterState insertedChecked)) (sym (legWorld new))))
