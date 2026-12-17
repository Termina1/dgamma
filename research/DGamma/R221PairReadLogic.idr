module DGamma.R221PairReadLogic

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.Unified
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213LocalRowMaps
import DGamma.R213ProvisionIndependence
import DGamma.R214PairRuntime
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Use the public read class at a Fired edge's own dictionaries, action and
||| actual before-state. The old AB-specific read fold is not used.
public export
0 R221PairEdgeRead : {before, afterState : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  Transition before afterState -> Type
R221PairEdgeRead {before} (Fired nameEq keyEq action tag checked) =
  PairActionRead before nameEq keyEq action tag

||| Native read witnesses, one per actual edge; no law about an unknown
||| effect transformer is an input field.
public export
data R221PairReadSpine : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  Transitions first last -> Type where
  R221ReadEnd : {state : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    R221PairReadSpine (NoTransitions {state})
  R221ReadHead : {first, next, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    (edge : Transition first next) -> (rest : Transitions next last) ->
    (0 observed : R221PairEdgeRead edge) -> R221PairReadSpine rest ->
    R221PairReadSpine (MoreTransitions edge rest)

||| An actual generator supplies the native OccursIn index. Retrieve the
||| read at that exact transition, without inferring any equality of ordinals.
export
0 r221PairReadAt : {first, last, before, afterState : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {trace : Transitions first last} -> (edge : Transition before afterState) ->
  R221PairReadSpine trace -> OccursIn edge trace -> R221PairEdgeRead edge
r221PairReadAt _ (R221ReadHead head rest observed tail) OccursHere = observed
r221PairReadAt edge (R221ReadHead head rest observed tail) (OccursLater later) =
  r221PairReadAt edge tail later

||| Supply each genuine exact before-Finish read to the public provision
||| stage inverter. Other supported native actions do not need a local read.
export
0 r221ProvisionReads : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {trace : Transitions first last} -> R221PairReadSpine trace -> ProvisionRowReads trace
r221ProvisionReads R221ReadEnd = ProvisionRowsEnd
r221ProvisionReads (R221ReadHead edge rest observed tail) =
  ProvisionRowsStep edge rest (forgetRead edge observed) (r221ProvisionReads tail)
  where
    0 forgetRead : {before, afterState : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      (edge : Transition before afterState) -> R221PairEdgeRead edge -> ProvisionEdgeRead edge
    forgetRead (Fired nameEq keyEq action tag checked) found = case found of
      PairInsert => ()
      PairRemove => ()
      PairRetire => ()
      PairBegin => ()
      PairFinish exact => (Refl, Right exact)

||| The actual forward runtime touches at most the owner's row. In the
||| Finish case compute from the observed singleton and empty declarations,
||| not from an assumed empty input row or a transported AB read.
export
0 r221PairNativeRow : (before : SystemState Nat ToyKey ToyValue ToyRuntime String) ->
  (nameEq : DecEq Nat) -> (keyEq : DecEq ToyKey) -> (action : Action Nat ToyKey ToyValue ToyRuntime String) ->
  (tag : RuleTag) -> PairActionRead before nameEq keyEq action tag ->
  TotalRowMap Nat ToyKey ToyRuntime ToyValue (actionOwner action)
    (traceGeneratorRuntimeMap (ActualForwardRuntime {actor = actionOwner action} before nameEq keyEq action tag))
r221PairNativeRow before nameEq keyEq _ _ PairInsert =
  totalRowCongruence (\origin => Refl) (totalRowWrite nameEq _ (const emptyContext))
r221PairNativeRow before nameEq keyEq _ _ PairRemove =
  totalRowCongruence (\origin => Refl) (totalRowWrite nameEq _ (const emptyContext))
r221PairNativeRow before nameEq keyEq _ _ PairRetire =
  totalRowCongruence (\origin => Refl) (totalRowIdentity _)
r221PairNativeRow before nameEq keyEq _ _ PairBegin =
  totalRowCongruence (\origin => Refl) (totalRowIdentity _)
r221PairNativeRow before nameEq keyEq (LAdvance actor) LFinishTag (PairFinish exact) =
  totalRowCongruence (clearAt actor exact) (totalRowWrite nameEq actor (const emptyContext))
  where
    0 clearAt : (selected : Nat) ->
      lookupFiber @{nameEq} selected (registry before) =
        Just (setFiberLifecycle (freshFiber r174ProvisionParent Root) (Reloading [r174ProvisionParentStep] id EmptyView)) ->
      (origin : EffectState Nat ToyKey ToyValue ToyRuntime) ->
      partialEffectMapFor nameEq keyEq (LAdvance selected) LFinishTag before origin =
      Just (setEffectTable @{nameEq} selected emptyContext origin)
    clearAt selected found (MkEffectState ambient tables) = rewrite found in
      rewrite noOwnedValues (restrictOwnedPreservingOrder @{keyEq} toyEmptySpec (tables selected)) in Refl

||| Complete row law for every Eq.54 generator justified by native reads:
||| actual forwards, iterator forwards, and the actual yielded inverses.
export
0 r221PairGeneratorRows : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {trace : Transitions first last} -> R221PairReadSpine trace ->
  (actor : Nat) -> (generator : TraceEffectGenerator Nat ToyKey ToyRuntime String ToyValue actor trace) ->
  TotalRowMap Nat ToyKey ToyRuntime ToyValue actor (traceGeneratorMap generator)
r221PairGeneratorRows {trace} reads actor generator = classify actor generator
  where
    0 projectsYield : {owner : Nat} ->
      (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue owner trace) ->
      (origin, next : EffectState Nat ToyKey ToyValue ToyRuntime) ->
      (undo : PartialEffectMap Nat ToyKey ToyValue ToyRuntime) ->
      (continuation : IteratorContinuation ToyKey ToyValue ToyRuntime String) ->
      iteratorStageOutcome stage origin = Just (IteratorYielded next undo continuation) ->
      iteratorStageEffect stage origin = Just (next, undo, continuation)
    projectsYield (StageFromAdvance ne ke _ tag checked location fiber found remaining acc view life step rest reach)
      origin next undo continuation seen = rewrite seen in Refl

    0 stageRuns : {owner : Nat} ->
      (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue owner trace) ->
      (semantics : ProvisionStageSemantics stage) -> (origin : EffectState Nat ToyKey ToyValue ToyRuntime) ->
      iteratorStageEffect stage origin = Just
        (setEffectTable @{stageNameEq semantics} owner emptyContext origin,
         yieldedInverseEffectMap (stageNameEq semantics) (stageKeyEq semantics) owner toyEmptySpec id,
         MkIteratorContinuation {deps = []} {provision = toyEmptySpec} [])
    stageRuns stage semantics origin = projectsYield stage origin _ _ _ (stageEvaluates semantics origin)

    0 forwardProject : {owner : Nat} ->
      (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue owner trace) ->
      (origin : EffectState Nat ToyKey ToyValue ToyRuntime) ->
      traceGeneratorMap (IteratorForwardGenerator stage) origin =
        map (\(next, undo, continuation) => next) (iteratorStageEffect stage origin)
    forwardProject (StageFromAdvance ne ke _ tag checked location fiber found remaining acc view life step rest reach) origin = Refl

    0 inverseProject : {owner : Nat} ->
      (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue owner trace) ->
      (yieldOrigin, probe, next : EffectState Nat ToyKey ToyValue ToyRuntime) ->
      (undo : PartialEffectMap Nat ToyKey ToyValue ToyRuntime) ->
      (continuation : IteratorContinuation ToyKey ToyValue ToyRuntime String) ->
      iteratorStageEffect stage yieldOrigin = Just (next, undo, continuation) ->
      traceGeneratorMap (IteratorYieldedGenerator stage yieldOrigin) probe = undo probe
    inverseProject (StageFromAdvance ne ke _ tag checked location fiber found remaining acc view life step rest reach)
      yieldOrigin probe next undo continuation seen = rewrite seen in Refl

    0 inverseClears : (nameEq : DecEq Nat) -> (keyEq : DecEq ToyKey) -> (owner : Nat) ->
      (probe : EffectState Nat ToyKey ToyValue ToyRuntime) ->
      yieldedInverseEffectMap nameEq keyEq owner toyEmptySpec id probe =
        Just (setEffectTable @{nameEq} owner emptyContext probe)
    inverseClears nameEq keyEq owner (MkEffectState ambient tables) =
      rewrite noOwnedValues (restrictOwnedPreservingOrder @{keyEq} toyEmptySpec (tables owner)) in Refl

    0 forwardRow : {owner : Nat} ->
      (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue owner trace) ->
      (semantics : ProvisionStageSemantics stage) ->
      TotalRowMap Nat ToyKey ToyRuntime ToyValue owner (traceGeneratorMap (IteratorForwardGenerator stage))
    forwardRow stage semantics = totalRowCongruence
      (\origin => trans (forwardProject stage origin)
        (cong (map (\(next, undo, continuation) => next)) (stageRuns stage semantics origin)))
      (totalRowWrite (stageNameEq semantics) _ (const emptyContext))

    0 inverseRow : {owner : Nat} ->
      (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue owner trace) ->
      (semantics : ProvisionStageSemantics stage) ->
      (yieldOrigin : EffectState Nat ToyKey ToyValue ToyRuntime) ->
      TotalRowMap Nat ToyKey ToyRuntime ToyValue owner (traceGeneratorMap (IteratorYieldedGenerator stage yieldOrigin))
    inverseRow stage semantics yieldOrigin = totalRowCongruence
      (\probe => trans (inverseProject stage yieldOrigin probe _ _ _ (stageRuns stage semantics yieldOrigin))
        (inverseClears (stageNameEq semantics) (stageKeyEq semantics) _ probe))
      (totalRowWrite (stageNameEq semantics) _ (const emptyContext))

    0 classify : (owner : Nat) -> (which : TraceEffectGenerator Nat ToyKey ToyRuntime String ToyValue owner trace) ->
      TotalRowMap Nat ToyKey ToyRuntime ToyValue owner (traceGeneratorMap which)
    classify owner (ActualForwardGenerator before afterState ne ke action tag checked location matches) =
      case matches of
        Refl => r221PairNativeRow before ne ke action tag
          (r221PairReadAt (Fired {before} {afterState} ne ke action tag checked) reads location)
    classify owner (IteratorForwardGenerator stage) = forwardRow stage (observeProvisionStage (r221ProvisionReads reads) stage)
    classify owner (IteratorYieldedGenerator stage origin) = inverseRow stage (observeProvisionStage (r221ProvisionReads reads) stage) origin

||| Full generator-monoid independence and native outcome/undo stability
||| from the actual read spine, using the checked disjoint-row commutator.
export
0 r221PairIndependenceFromReads : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {trace : Transitions first last} -> (keyEq : DecEq ToyKey) ->
  R221PairReadSpine trace -> TraceIndependent Nat ToyKey ToyRuntime String ToyValue keyEq trace
r221PairIndependenceFromReads {trace} keyEq reads =
  traceIndependentFromTotalRows (the (DecEq Nat) %search) keyEq (r221PairGeneratorRows reads)
    (\left, right, distinct, stage, foreign, origin =>
      stable stage (observeProvisionStage (r221ProvisionReads reads) stage) (runTraceEffectTransformation foreign) origin)
  where
    0 stable : {actor : Nat} -> (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue actor trace) ->
      ProvisionStageSemantics stage -> (foreign : PartialEffectMap Nat ToyKey ToyValue ToyRuntime) ->
      (origin : EffectState Nat ToyKey ToyValue ToyRuntime) -> IteratorOutcomeStableUnder keyEq stage foreign origin
    stable stage semantics foreign origin = observe (foreign origin) Refl
      where
        0 observe : (result : Maybe (EffectState Nat ToyKey ToyValue ToyRuntime)) -> foreign origin = result ->
          IteratorOutcomeStableUnder keyEq stage foreign origin
        observe Nothing exact = rewrite exact in ()
        observe (Just moved) exact = rewrite exact in rewrite stageEvaluates semantics moved in
          rewrite stageEvaluates semantics origin in
            IteratorSuccessfulYieldsAgree Refl (\probe => PartialDefined (effectStateReflexive keyEq _))
