module DGamma.R213ProvisionIndependence

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.Unified
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213LocalRowMaps
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Empty *declaration*, not empty key type: capability confinement implies
||| a normalization result always clears its row, even on arbitrary origins.
public export
0 noOwnedValues : {key : Type} -> {value : key -> Type} ->
  (table : OwnedTable key value (MkCoeffectSpec [] UniqueNil)) ->
  ownedValues table = emptyContext
noOwnedValues (MkOwnedTable (MkCoeffectContext [] UniqueNil) sound) = Refl
noOwnedValues (MkOwnedTable (MkCoeffectContext (Bind selected observed :: rows) unique) sound) =
  case sound selected Here of _ impossible

||| The actual pre-Finish lookup distinguishes the idle iterator from the
||| still-unexecuted registration callback. A tag alone does not distinguish.
public export
ProvisionAdvanceRead : (nameEq : DecEq Nat) -> (actor : Nat) ->
  SystemState Nat ToyKey ToyValue ToyRuntime String -> Type
ProvisionAdvanceRead nameEq actor source =
  Either
    (lookupFiber @{nameEq} actor (registry source) =
      Just (setFiberLifecycle (freshFiber (MkComponent toyEmptySpec toyEmptySpec []) Root) (Reloading [] id EmptyView)))
    (lookupFiber @{nameEq} actor (registry source) =
      Just (setFiberLifecycle (freshFiber r174ProvisionParent Root) (Reloading [r174ProvisionParentStep] id EmptyView)))

public export
ProvisionEdgeRead : {first, next : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  Transition first next -> Type
ProvisionEdgeRead {first} (Fired nameEq keyEq (LAdvance actor) tag checked) =
  (tag = LFinishTag, ProvisionAdvanceRead nameEq actor first)
ProvisionEdgeRead (Fired _ _ (LUnload _) _ _) = Void
ProvisionEdgeRead (Fired _ _ _ _ _) = Unit

||| Trace-local runtime class; no assumptions about states at arbitrary
||| application origins, and no association of action values to ordinals.
public export
data ProvisionRowReads : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  Transitions first last -> Type where
  ProvisionRowsEnd : {state : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    ProvisionRowReads (NoTransitions {state})
  ProvisionRowsStep : {first, next, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    (head : Transition first next) -> (rest : Transitions next last) ->
    (0 observed : ProvisionEdgeRead head) -> ProvisionRowReads rest ->
    ProvisionRowReads (MoreTransitions head rest)

0 observedProvisionEdge : {first, last, before, afterState : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {trace : Transitions first last} -> (edge : Transition before afterState) ->
  ProvisionRowReads trace -> OccursIn edge trace -> ProvisionEdgeRead edge
observedProvisionEdge _ (ProvisionRowsStep head rest observed tail) OccursHere = observed
observedProvisionEdge edge (ProvisionRowsStep head rest observed tail) (OccursLater later) =
  observedProvisionEdge edge tail later

||| Common exact evaluator payload for a reachable registration-only stage.
||| The undo is the native yielded inverse (not an assumed identity map).
public export
record ProvisionStageSemantics
  {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String}
  {trace : Transitions first last} {actor : Nat}
  (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue actor trace) where
  constructor MkProvisionStageSemantics
  stageNameEq : DecEq Nat
  stageKeyEq : DecEq ToyKey
  0 stageEvaluates : (origin : EffectState Nat ToyKey ToyValue ToyRuntime) ->
    iteratorStageOutcome stage origin = Just (IteratorYielded
      (setEffectTable @{stageNameEq} actor emptyContext origin)
      (yieldedInverseEffectMap stageNameEq stageKeyEq actor toyEmptySpec id)
      (MkIteratorContinuation {deps = []} {provision = toyEmptySpec} []))

||| Inversion on the native occurrence and actual remaining singleton. An
||| idle Finish cannot produce a stage; registration Finish does produce a
||| stage with the original no-dependency, constant tagged callback.
public export
0 observeProvisionStage : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {trace : Transitions first last} -> {actor : Nat} -> ProvisionRowReads trace ->
  (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue actor trace) -> ProvisionStageSemantics stage
observeProvisionStage rows
  (StageFromAdvance {before} {afterState} nameEq keyEq actor tag checked position fiber found remaining acc view life step rest partialSuffix) =
    case observedProvisionEdge (Fired {before} {afterState} nameEq keyEq (LAdvance actor) tag checked) rows position of
      (_, Left idle) => case justInjective (trans (sym found) idle) of
        Refl => case life of
          Refl => void (noStage partialSuffix)
      (_, Right parent) => case justInjective (trans (sym found) parent) of
        Refl => case life of
          Refl => case partialSuffix of
            SuffixHere => MkProvisionStageSemantics nameEq keyEq
              (\(MkEffectState ambient tables) =>
                rewrite noOwnedValues (restrictOwnedPreservingOrder @{keyEq} toyEmptySpec (tables actor)) in Refl)
            SuffixLater none => void (noStage none)
  where
    0 noStage : {item : Type} -> {head : item} -> {tail : List item} ->
      ReachableSuffix [] (head :: tail) -> Void
    noStage SuffixHere impossible
    noStage (SuffixLater earlier) impossible

0 provisionStageEffectRuns : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {trace : Transitions first last} -> {actor : Nat} ->
  (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue actor trace) ->
  (semantics : ProvisionStageSemantics stage) -> (origin : EffectState Nat ToyKey ToyValue ToyRuntime) ->
  iteratorStageEffect stage origin = Just
    (setEffectTable @{stageNameEq semantics} actor emptyContext origin,
     yieldedInverseEffectMap (stageNameEq semantics) (stageKeyEq semantics) actor toyEmptySpec id,
     MkIteratorContinuation {deps = []} {provision = toyEmptySpec} [])
provisionStageEffectRuns stage@(StageFromAdvance nameEq keyEq n tag checked location fiber found remaining acc view life step rest suffix) semantics origin =
  rewrite stageEvaluates semantics origin in Refl

||| The yielded inverse is a genuine clear of the owning actor's row.
0 provisionStageInverseClears : (nameEq : DecEq Nat) -> (keyEq : DecEq ToyKey) -> (actor : Nat) ->
  (origin : EffectState Nat ToyKey ToyValue ToyRuntime) ->
  yieldedInverseEffectMap nameEq keyEq actor toyEmptySpec id origin =
  Just (setEffectTable @{nameEq} actor emptyContext origin)
provisionStageInverseClears nameEq keyEq actor (MkEffectState ambient tables) =
  rewrite noOwnedValues (restrictOwnedPreservingOrder @{keyEq} toyEmptySpec (tables actor)) in Refl

||| Unlike the rejected exhaustive dispatcher, this spine owns a row law
||| produced at each real native edge, with no generic inversion of tags.
public export
data ProvisionNativeRows : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  Transitions first last -> Type where
  NativeRowsEnd : {state : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    ProvisionNativeRows (NoTransitions {state})
  NativeRowsStep : {first, next, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    (head : Transition first next) -> (rest : Transitions next last) ->
    (0 locally : TotalRowMap Nat ToyKey ToyRuntime ToyValue (transitionActor head) (partialEffectMap head)) ->
    ProvisionNativeRows rest -> ProvisionNativeRows (MoreTransitions head rest)

||| No-dependency registration outcome and undo are stable under *any*
||| moved origin on which the foreign map is defined. The stored stage's
||| continuation is fixed and its actual undo gets the same at-application row.
0 provisionYieldStable : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {trace : Transitions first last} -> {actor : Nat} ->
  (keyEq : DecEq ToyKey) -> (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue actor trace) ->
  ProvisionStageSemantics stage -> (foreign : PartialEffectMap Nat ToyKey ToyValue ToyRuntime) ->
  (origin : EffectState Nat ToyKey ToyValue ToyRuntime) -> IteratorOutcomeStableUnder keyEq stage foreign origin
provisionYieldStable keyEq stage semantics foreign origin = observe (foreign origin) Refl
  where
    0 observe : (result : Maybe (EffectState Nat ToyKey ToyValue ToyRuntime)) -> foreign origin = result ->
      IteratorOutcomeStableUnder keyEq stage foreign origin
    observe Nothing exact = rewrite exact in ()
    observe (Just moved) exact = rewrite exact in rewrite stageEvaluates semantics moved in
      rewrite stageEvaluates semantics origin in
        IteratorSuccessfulYieldsAgree Refl (\probe => PartialDefined (effectStateReflexive keyEq _))
