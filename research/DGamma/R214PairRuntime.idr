module DGamma.R214PairRuntime

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.Unified
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213LocalRowMaps
import DGamma.R213ProvisionIndependence
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import Data.List
import Data.List.Elem
import Decidable.Decidable
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native read class. Only the two genuine Finish events need a registry
||| observation. No evaluator, effect map, generator, or commutation in it.
public export
data PairActionRead : SystemState Nat ToyKey ToyValue ToyRuntime String ->
  DecEq Nat -> DecEq ToyKey -> Action Nat ToyKey ToyValue ToyRuntime String -> RuleTag -> Type where
  PairInsert : {before : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    {nameEq : DecEq Nat} -> {keyEq : DecEq ToyKey} ->
    {actor : Nat} -> {parent : Parent Nat} -> {component : Component ToyKey ToyValue ToyRuntime String} ->
    PairActionRead before nameEq keyEq (OInsert actor parent component) OInsertTag
  PairRemove : {before : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    {nameEq : DecEq Nat} -> {keyEq : DecEq ToyKey} -> {actor : Nat} ->
    PairActionRead before nameEq keyEq (ORemove actor) ORemoveTag
  PairRetire : {before : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    {nameEq : DecEq Nat} -> {keyEq : DecEq ToyKey} -> {actor : Nat} ->
    PairActionRead before nameEq keyEq (ORetire actor) ORetireTag
  PairBegin : {before : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    {nameEq : DecEq Nat} -> {keyEq : DecEq ToyKey} -> {actor : Nat} ->
    PairActionRead before nameEq keyEq (LBegin actor) LBeginTag
  PairFinish : {before : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    {nameEq : DecEq Nat} -> {keyEq : DecEq ToyKey} -> {actor : Nat} ->
    (0 found : lookupFiber @{nameEq} actor (registry before) =
      Just (setFiberLifecycle (freshFiber r174ProvisionParent Root) (Reloading [r174ProvisionParentStep] id EmptyView))) ->
    PairActionRead before nameEq keyEq (LAdvance actor) LFinishTag

||| Read at the actual before-state using the actual dictionary. Normalizing
||| the empty owned specification does not assume an empty application row.
0 pairFinishClears : (nameEq : DecEq Nat) -> (keyEq : DecEq ToyKey) -> (actor : Nat) ->
  (before : SystemState Nat ToyKey ToyValue ToyRuntime String) ->
  lookupFiber @{nameEq} actor (registry before) =
    Just (setFiberLifecycle (freshFiber r174ProvisionParent Root) (Reloading [r174ProvisionParentStep] id EmptyView)) ->
  (origin : EffectState Nat ToyKey ToyValue ToyRuntime) ->
  partialEffectMapFor nameEq keyEq (LAdvance actor) LFinishTag before origin =
    Just (setEffectTable @{nameEq} actor emptyContext origin)
pairFinishClears nameEq keyEq actor before found (MkEffectState ambient tables) =
  rewrite found in
    rewrite noOwnedValues (restrictOwnedPreservingOrder @{keyEq} toyEmptySpec (tables actor)) in Refl

||| Pointwise effect-word normal form. Both cases are total on every origin;
||| clear carries the matched descriptor's actual equality dictionary.
public export
data RowReset : (actor : Nat) -> PartialEffectMap Nat ToyKey ToyValue ToyRuntime -> Type where
  RuntimeIdle : {actor : Nat} -> {runtime : PartialEffectMap Nat ToyKey ToyValue ToyRuntime} ->
    (0 runs : (origin : EffectState Nat ToyKey ToyValue ToyRuntime) -> runtime origin = Just origin) ->
    RowReset actor runtime
  RuntimeClear : {actor : Nat} -> {runtime : PartialEffectMap Nat ToyKey ToyValue ToyRuntime} ->
    (dictionary : DecEq Nat) ->
    (0 runs : (origin : EffectState Nat ToyKey ToyValue ToyRuntime) ->
      runtime origin = Just (setEffectTable @{dictionary} actor emptyContext origin)) ->
    RowReset actor runtime

||| Runtime classification consumes a read, not a Fired proof or a law
||| supplied about the operational effect map.
0 pairReadReset : (before : SystemState Nat ToyKey ToyValue ToyRuntime String) ->
  (nameEq : DecEq Nat) -> (keyEq : DecEq ToyKey) -> (action : Action Nat ToyKey ToyValue ToyRuntime String) -> (tag : RuleTag) ->
  PairActionRead before nameEq keyEq action tag ->
  RowReset (actionOwner action)
    (traceGeneratorRuntimeMap (ActualForwardRuntime {actor = actionOwner action} before nameEq keyEq action tag))
pairReadReset before nameEq keyEq _ _ PairInsert = RuntimeClear nameEq (\origin => Refl)
pairReadReset before nameEq keyEq _ _ PairRemove = RuntimeClear nameEq (\origin => Refl)
pairReadReset before nameEq keyEq _ _ PairRetire = RuntimeIdle (\origin => Refl)
pairReadReset before nameEq keyEq _ _ PairBegin = RuntimeIdle (\origin => Refl)
pairReadReset before nameEq keyEq _ _ (PairFinish found) = RuntimeClear nameEq (pairFinishClears nameEq keyEq _ before found)

||| Read only the fields of the actual transition; the checked equation is
||| carried by the value but not inspected or compared to another proof.
0 pairActionAt : {before, afterState : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  Transition before afterState -> Type
pairActionAt {before} (Fired nameEq keyEq action tag checked) = PairActionRead before nameEq keyEq action tag

||| Attached to the native transition values. This extension has no effect
||| laws, only a finite read classification on each native spine cell.
data PairReadSpine : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  Transitions first last -> Type where
  PairReadEnd : {state : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    PairReadSpine (NoTransitions {state})
  PairReadHead : {first, next, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    (edge : Transition first next) -> (rest : Transitions next last) ->
    (0 observed : pairActionAt edge) -> PairReadSpine rest -> PairReadSpine (MoreTransitions edge rest)

0 appendPairReads : {first, middle, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {front : Transitions first middle} -> {back : Transitions middle last} ->
  PairReadSpine front -> PairReadSpine back -> PairReadSpine (appendTransitions front back)
appendPairReads PairReadEnd right = right
appendPairReads {back} (PairReadHead edge rest observed tail) right =
  PairReadHead edge (appendTransitions rest back) observed (appendPairReads tail right)

0 pairPrefixReads : PairReadSpine (licensedTrace r213PairPrefix)
pairPrefixReads = PairReadHead _ _ PairInsert (PairReadHead _ _ PairInsert PairReadEnd)

||| Actual before-state cut 5 contains actor 4's native singleton iterator.
0 pairLeftCoreReads : PairReadSpine (licensedTrace r213PairLeftCore)
pairLeftCoreReads = PairReadHead _ _ PairInsert (PairReadHead _ _ PairRetire
  (PairReadHead _ _ (PairFinish Refl) (PairReadHead _ _ PairRemove PairReadEnd)))

0 pairLeftTailReads : PairReadSpine (licensedTrace r213PairLeftTail)
pairLeftTailReads = PairReadHead _ _ PairInsert (PairReadHead _ _ PairRetire (PairReadHead _ _ PairRemove PairReadEnd))

||| Actual before-state cut 13 contains actor 0's native singleton iterator.
0 pairRightCoreReads : PairReadSpine (licensedTrace r213PairRightCore)
pairRightCoreReads = PairReadHead _ _ PairInsert (PairReadHead _ _ PairRetire
  (PairReadHead _ _ (PairFinish Refl) (PairReadHead _ _ PairRemove PairReadEnd)))

0 pairRightTailReads : PairReadSpine (licensedTrace r213PairRightTail)
pairRightTailReads = PairReadHead _ _ PairInsert (PairReadHead _ _ PairRetire (PairReadHead _ _ PairRemove PairReadEnd))

||| Literal append of the exact native segments, with the two Begin cells;
||| no alternate trace, equality of registries or positional proxy.
0 pairReads : PairReadSpine (licensedTrace r213PairPlan)
pairReads = appendPairReads pairPrefixReads
  (PairReadHead _ _ PairBegin (appendPairReads pairLeftCoreReads (appendPairReads pairLeftTailReads
    (PairReadHead _ _ PairBegin (appendPairReads pairRightCoreReads pairRightTailReads)))))

||| Value membership is sufficient for the executable descriptor. We do not
||| conclude any physical equality of source ordinals from this witness.
0 pairReadAt : {first, last, before, afterState : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {trace : Transitions first last} -> (edge : Transition before afterState) ->
  PairReadSpine trace -> OccursIn edge trace -> pairActionAt edge
pairReadAt _ (PairReadHead head rest observed tail) OccursHere = observed
pairReadAt edge (PairReadHead head rest observed tail) (OccursLater later) = pairReadAt edge tail later

||| Classify the actual runtime descriptor after selecting the native read
||| from this one original. The owner is still the action's owner, not a
||| separately supplied actor index.
0 pairActualDescriptor : (before, afterState : SystemState Nat ToyKey ToyValue ToyRuntime String) ->
  (nameEq : DecEq Nat) -> (keyEq : DecEq ToyKey) -> (action : Action Nat ToyKey ToyValue ToyRuntime String) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (0 occurrence : OccursIn (Fired {before} {afterState} nameEq keyEq action tag checked) (licensedTrace r213PairPlan)) ->
  RowReset (actionOwner action)
    (traceGeneratorRuntimeMap (ActualForwardRuntime {actor = actionOwner action} before nameEq keyEq action tag))
pairActualDescriptor before afterState nameEq keyEq action tag checked occurrence =
  pairReadReset before nameEq keyEq action tag
    (pairReadAt (Fired {before} {afterState} nameEq keyEq action tag checked) pairReads occurrence)

||| Read-only forgetful map to the previously checked stage inversion input.
||| No idle-Finish case is supplied: both real Finish reads are singletons.
0 pairProvisionEdge : {before, afterState : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  (edge : Transition before afterState) -> (0 observed : pairActionAt edge) -> ProvisionEdgeRead edge
pairProvisionEdge (Fired nameEq keyEq action tag checked) observed =
  case observed of
    PairInsert => ()
    PairRemove => ()
    PairRetire => ()
    PairBegin => ()
    PairFinish found => (Refl, Right found)

0 pairProvisionFold : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {trace : Transitions first last} -> PairReadSpine trace -> ProvisionRowReads trace
pairProvisionFold PairReadEnd = ProvisionRowsEnd
pairProvisionFold (PairReadHead edge rest observed tail) =
  ProvisionRowsStep edge rest (pairProvisionEdge edge observed) (pairProvisionFold tail)

public export
0 r214PairProvisionReads : ProvisionRowReads (licensedTrace r213PairPlan)
r214PairProvisionReads = pairProvisionFold pairReads

||| If the native failure-aware outcome yields, its successful projection
||| exposes exactly the same payload. This statement avoids equating two
||| unrelated stuck case eliminators.
0 stageEffectProjectsYield : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {trace : Transitions first last} -> {actor : Nat} ->
  (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue actor trace) ->
  (origin, next : EffectState Nat ToyKey ToyValue ToyRuntime) ->
  (undo : PartialEffectMap Nat ToyKey ToyValue ToyRuntime) ->
  (continuation : IteratorContinuation ToyKey ToyValue ToyRuntime String) ->
  iteratorStageOutcome stage origin = Just (IteratorYielded next undo continuation) ->
  iteratorStageEffect stage origin = Just (next, undo, continuation)
stageEffectProjectsYield (StageFromAdvance ne ke _ tag checked location fiber found remaining acc view life step rest reach) origin next undo continuation observed =
  rewrite observed in Refl

||| Commuting diagram between proof-free forward generator runtime and the
||| public successful-stage observation. No choice of new dictionaries.
0 forwardGeneratorProjectsStage : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {trace : Transitions first last} -> {actor : Nat} ->
  (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue actor trace) ->
  (origin : EffectState Nat ToyKey ToyValue ToyRuntime) ->
  traceGeneratorMap (IteratorForwardGenerator stage) origin =
    map (\(next, undo, continuation) => next) (iteratorStageEffect stage origin)
forwardGeneratorProjectsStage (StageFromAdvance ne ke _ tag checked location fiber found remaining acc view life step rest reach) origin = Refl

||| The yielded generator obtains the inverse at the specified yield-origin,
||| then applies it at a different arbitrary probe.
0 yieldedGeneratorProjectsStage : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {trace : Transitions first last} -> {actor : Nat} ->
  (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue actor trace) ->
  (yieldOrigin, probe, next : EffectState Nat ToyKey ToyValue ToyRuntime) ->
  (undo : PartialEffectMap Nat ToyKey ToyValue ToyRuntime) ->
  (continuation : IteratorContinuation ToyKey ToyValue ToyRuntime String) ->
  iteratorStageEffect stage yieldOrigin = Just (next, undo, continuation) ->
  traceGeneratorMap (IteratorYieldedGenerator stage yieldOrigin) probe = undo probe
yieldedGeneratorProjectsStage (StageFromAdvance ne ke _ tag checked location fiber found remaining acc view life step rest reach) yieldOrigin probe next undo continuation observed =
  rewrite observed in Refl

||| The concrete read fold licenses the R213 inversion of *every* native
||| stage, so the two singleton suffixes yield no-dependency resets.
0 pairStageSemantics : {actor : Nat} ->
  (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue actor (licensedTrace r213PairPlan)) ->
  ProvisionStageSemantics stage
pairStageSemantics = observeProvisionStage r214PairProvisionReads

0 pairStageEffectRuns : {actor : Nat} ->
  (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue actor (licensedTrace r213PairPlan)) ->
  (semantics : ProvisionStageSemantics stage) -> (origin : EffectState Nat ToyKey ToyValue ToyRuntime) ->
  iteratorStageEffect stage origin = Just
    (setEffectTable @{stageNameEq semantics} actor emptyContext origin,
     yieldedInverseEffectMap (stageNameEq semantics) (stageKeyEq semantics) actor toyEmptySpec id,
     MkIteratorContinuation {deps = []} {provision = toyEmptySpec} [])
pairStageEffectRuns stage semantics origin =
  stageEffectProjectsYield stage origin _ _ _ (stageEvaluates semantics origin)

||| The native yielded inverse is a clear at the arbitrary application probe,
||| even though its local callback is id: owned restriction precedes callback.
0 pairInverseRuns : (nameEq : DecEq Nat) -> (keyEq : DecEq ToyKey) -> (actor : Nat) ->
  (probe : EffectState Nat ToyKey ToyValue ToyRuntime) ->
  yieldedInverseEffectMap nameEq keyEq actor toyEmptySpec id probe =
    Just (setEffectTable @{nameEq} actor emptyContext probe)
pairInverseRuns nameEq keyEq actor (MkEffectState ambient tables) =
  rewrite noOwnedValues (restrictOwnedPreservingOrder @{keyEq} toyEmptySpec (tables actor)) in Refl

0 pairForwardReset : {actor : Nat} ->
  (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue actor (licensedTrace r213PairPlan)) ->
  (semantics : ProvisionStageSemantics stage) ->
  RowReset actor (traceGeneratorMap (IteratorForwardGenerator stage))
pairForwardReset stage semantics = RuntimeClear (stageNameEq semantics) (\origin =>
  trans (forwardGeneratorProjectsStage stage origin)
    (cong (map (\(next, undo, continuation) => next)) (pairStageEffectRuns stage semantics origin)))

0 pairYieldedReset : {actor : Nat} ->
  (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue actor (licensedTrace r213PairPlan)) ->
  (semantics : ProvisionStageSemantics stage) -> (yieldOrigin : EffectState Nat ToyKey ToyValue ToyRuntime) ->
  RowReset actor (traceGeneratorMap (IteratorYieldedGenerator stage yieldOrigin))
pairYieldedReset {actor} stage semantics yieldOrigin = RuntimeClear (stageNameEq semantics) (\probe =>
  trans (yieldedGeneratorProjectsStage stage yieldOrigin probe _ _ _
      (pairStageEffectRuns stage semantics yieldOrigin))
    (pairInverseRuns (stageNameEq semantics) (stageKeyEq semantics) actor probe))

||| Complete Eq.54 generator classification on the exact native source.
||| Change only the owner index via the old generator's own owner equation.
||| Each effect law is over the proof-free runtime selected by that constructor.
public export
0 r214PairGeneratorReset : (actor : Nat) ->
  (generator : TraceEffectGenerator Nat ToyKey ToyRuntime String ToyValue actor (licensedTrace r213PairPlan)) ->
  RowReset actor (traceGeneratorMap generator)
r214PairGeneratorReset actor (ActualForwardGenerator before afterState ne ke action tag checked location matches) =
  case matches of
    Refl => pairActualDescriptor before afterState ne ke action tag checked location
r214PairGeneratorReset actor (IteratorForwardGenerator stage) = pairForwardReset stage (pairStageSemantics stage)
r214PairGeneratorReset actor (IteratorYieldedGenerator stage yieldOrigin) =
  pairYieldedReset stage (pairStageSemantics stage) yieldOrigin

||| Reuse the checked nonempty-key commutation algebra on an exact pointwise
||| normal form. No comparison of DecEq records or function extensionality.
0 resetRowLaw : (actor : Nat) -> {runtime : PartialEffectMap Nat ToyKey ToyValue ToyRuntime} ->
  RowReset actor runtime -> TotalRowMap Nat ToyKey ToyRuntime ToyValue actor runtime
resetRowLaw actor (RuntimeIdle runs) = totalRowCongruence runs (totalRowIdentity actor)
resetRowLaw actor (RuntimeClear dictionary runs) =
  totalRowCongruence runs (totalRowWrite dictionary actor (const emptyContext))

||| Genuine outcome stability, not just preservation of the forward map at
||| reachable worlds. Both actual yields have the same continuation and the
||| same inverse at every probe, for any foreign map defining the moved origin.
0 pairStageStable : (keyEq : DecEq ToyKey) -> {actor : Nat} ->
  (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue actor (licensedTrace r213PairPlan)) ->
  ProvisionStageSemantics stage -> (foreign : PartialEffectMap Nat ToyKey ToyValue ToyRuntime) ->
  (origin : EffectState Nat ToyKey ToyValue ToyRuntime) -> IteratorOutcomeStableUnder keyEq stage foreign origin
pairStageStable keyEq stage semantics foreign origin = observe (foreign origin) Refl
  where
    0 observe : (result : Maybe (EffectState Nat ToyKey ToyValue ToyRuntime)) -> foreign origin = result ->
      IteratorOutcomeStableUnder keyEq stage foreign origin
    observe Nothing exact = rewrite exact in ()
    observe (Just moved) exact = rewrite exact in rewrite stageEvaluates semantics moved in
      rewrite stageEvaluates semantics origin in
        IteratorSuccessfulYieldsAgree Refl (\probe => PartialDefined (effectStateReflexive keyEq _))

||| The missing field of the *original* R213 bundle: all full generated
||| monoids on arbitrary origins commute for distinct actors, and every
||| reachable iterator stage keeps the native continuation and yielded inverse.
public export
0 r214PairIndependent :
  TraceIndependent Nat ToyKey ToyRuntime String ToyValue (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan)
r214PairIndependent = traceIndependentFromTotalRows (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (\actor, generator => resetRowLaw actor (r214PairGeneratorReset actor generator))
  (\left, right, distinct, stage, foreign, origin =>
    pairStageStable (the (DecEq ToyKey) %search) stage (pairStageSemantics stage)
      (runTraceEffectTransformation foreign) origin)
