module DGamma.AllPremiseEffects

import DGamma.AllPremiseTape
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.R213LocalRowMaps
import DGamma.Unified
import Decidable.Equality
import Data.List.Elem

%default total
%unbound_implicits off

public export
E : Type
E = EffectState Nat () (const ()) ()

public export
Row : Type
Row = CoeffectContext () (const ())

public export
RowLaw : Nat -> PartialEffectMap Nat () (const ()) () -> Type
RowLaw = TotalRowMap Nat () () (const ())

public export
installing : {spec : CoeffectSpec ()} -> (tag : Maybe Nat) -> (table : OwnedTable () (const ()) spec) -> Actor
installing {spec} tag table = MkFiber (MkComponent emptySpec spec [installStep tag table])
  Root False emptyOwned (Reloading [installStep tag table] id EmptyView)

public export
data AdvanceRead : DecEq Nat -> Nat -> W -> Type where
  EmptyRead : {dict : DecEq Nat} -> {n : Nat} -> {before : W} -> (fiber : Actor) -> lookupFiber @{dict} n (registry before) = Just fiber ->
    (view : View Nat (dependencies (componentDependencies (fiberComponent fiber)))) ->
    fiberLifecycle fiber = Reloading [] id view -> AdvanceRead dict n before
  InstallRead : {dict : DecEq Nat} -> {n : Nat} -> {before : W} -> (spec : CoeffectSpec ()) -> (mark : Maybe Nat) -> (table : OwnedTable () (const ()) spec) ->
    lookupFiber @{dict} n (registry before) = Just (installing mark table) -> AdvanceRead dict n before

||| One local semantic certificate at each actual checked boundary. Advances
||| expose their concrete cursors so suffixes can't invent callbacks for C.
public export
EdgeRead : {before, after : W} -> Transition before after -> Type
EdgeRead {before} (Fired dict keyDict (LAdvance n) tag exact) =
  (tag = LFinishTag, AdvanceRead dict n before)
EdgeRead {before} (Fired dict keyDict (LUnload n) tag exact) =
  RowLaw n (partialEffectMapFor dict keyDict (LUnload n) tag before)
EdgeRead (Fired _ _ _ _ _) = Unit

public export
data EdgeReads : {first, last : W} -> Transitions first last -> Type where
  ReadsEnd : {state : W} -> EdgeReads (the (Transitions state state) NoTransitions)
  ReadsStep : {first, next, last : W} -> (head : Transition first next) -> (tail : Transitions next last) ->
    (0 read : EdgeRead head) -> EdgeReads tail -> EdgeReads (MoreTransitions head tail)

0 edgeAt : {first, last, before, after : W} -> {tape : Transitions first last} ->
  (edge : Transition before after) -> EdgeReads tape -> OccursIn edge tape -> EdgeRead edge
edgeAt _ (ReadsStep _ _ read _) OccursHere = read
edgeAt edge (ReadsStep _ _ _ rest) (OccursLater later) = edgeAt edge rest later

0 noStage : {a : Type} -> {head : a} -> {tail : List a} -> ReachableSuffix [] (head :: tail) -> Void
noStage SuffixHere impossible
noStage (SuffixLater _) impossible

0 finishRow : (dict : DecEq Nat) -> (keyDict : DecEq ()) -> (n : Nat) -> (before : W) ->
  AdvanceRead dict n before -> RowLaw n (partialEffectMapFor dict keyDict (LAdvance n) LFinishTag before)
finishRow dict keyDict n before (EmptyRead fiber found view life) =
  totalRowCongruence (\origin => rewrite found in rewrite life in Refl) (totalRowIdentity n)
finishRow dict keyDict n before (InstallRead spec tag table found) =
  totalRowCongruence (\origin => rewrite found in case origin of MkEffectState () _ => Refl)
    (totalRowWrite dict n (const (ownedValues table)))

captured : (keyDict : DecEq ()) -> (n : Nat) -> (spec : CoeffectSpec ()) -> E -> LocalState () (const ()) () spec
captured keyDict n spec input = MkLocalState (effectAmbient input)
  (restrictOwnedPreservingOrder @{keyDict} spec (effectTables input n))

record StageRead {first, last : W} {tape : Transitions first last} {n : Nat}
  (stage : IteratorStage Nat () () Void (const ()) n tape) where
  constructor MkStageRead
  stageNames : DecEq Nat
  stageKeys : DecEq ()
  stageSpec : CoeffectSpec ()
  stageRow : Row
  0 runs : (origin : E) -> iteratorStageOutcome stage origin = Just (IteratorYielded
    (setEffectTable @{stageNames} n stageRow origin)
    (yieldedInverseEffectMap stageNames stageKeys n stageSpec (const (captured stageKeys n stageSpec origin)))
    (MkIteratorContinuation {deps = []} {provision = stageSpec} []))

0 stageRead : {first, last : W} -> {tape : Transitions first last} -> {n : Nat} ->
  EdgeReads tape -> (stage : IteratorStage Nat () () Void (const ()) n tape) -> StageRead stage
stageRead reads (StageFromAdvance {before} {afterState} dict keyDict n tag checked at fiber found remaining acc view life step rest suffix) =
  case edgeAt (Fired {before} {afterState} dict keyDict (LAdvance n) tag checked) reads at of
    (_, EmptyRead expected look _ reload) => case justInjective (trans (sym found) look) of
      Refl => case trans (sym life) reload of
        Refl => void (noStage suffix)
    (_, InstallRead spec mark table look) => case justInjective (trans (sym found) look) of
      Refl => case life of
        Refl => case suffix of
          SuffixHere => MkStageRead dict keyDict spec (ownedValues table) (\(MkEffectState () _) => Refl)
          SuffixLater impossibleSuffix => void (noStage impossibleSuffix)

0 stepEffectRuns : {first, last : W} -> {tape : Transitions first last} -> {n : Nat} ->
  (stage : IteratorStage Nat () () Void (const ()) n tape) -> (read : StageRead stage) -> (origin : E) ->
  iteratorStageEffect stage origin = Just (setEffectTable @{stageNames read} n (stageRow read) origin,
    yieldedInverseEffectMap (stageNames read) (stageKeys read) n (stageSpec read)
      (const (captured (stageKeys read) n (stageSpec read) origin)),
    MkIteratorContinuation {deps = []} {provision = stageSpec read} [])
stepEffectRuns stage@(StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) read origin =
  rewrite runs read origin in Refl

0 inverseRow : (dict : DecEq Nat) -> (keyDict : DecEq ()) -> (n : Nat) ->
  (spec : CoeffectSpec ()) -> (birth : E) ->
  RowLaw n (yieldedInverseEffectMap dict keyDict n spec (const (captured keyDict n spec birth)))
inverseRow dict keyDict n spec (MkEffectState () ts) =
  totalRowCongruence (\(MkEffectState () _) => Refl)
    (totalRowWrite dict n (const (ownedValues (restrictOwnedPreservingOrder @{keyDict} spec (ts n)))))

0 actualRow : {before, after : W} -> (edge : Transition before after) -> EdgeRead edge ->
  RowLaw (actionOwner (transitionAction edge)) (partialEffectMap edge)
actualRow (Fired dict _ (OInsert n _ _) _ _) _ = totalRowWrite dict n (const emptyContext)
actualRow (Fired _ _ (ORetire n) _ _) _ = totalRowCongruence (\origin => Refl) (totalRowIdentity n)
actualRow (Fired dict _ (ORemove n) _ _) _ = totalRowWrite dict n (const emptyContext)
actualRow (Fired _ _ (LBegin n) _ _) _ = totalRowCongruence (\origin => Refl) (totalRowIdentity n)
actualRow {before} (Fired dict keyDict (LAdvance n) tag _) (same, read) = rewrite same in finishRow dict keyDict n before read
actualRow (Fired _ _ (LDivert n) _ _) _ = totalRowCongruence (\origin => Refl) (totalRowIdentity n)
actualRow (Fired _ _ (LLeave n) _ _) _ = totalRowCongruence (\origin => Refl) (totalRowIdentity n)
actualRow (Fired _ _ (LUnload n) _ _) read = read

0 forwardRuns : {first, last : W} -> {tape : Transitions first last} -> {n : Nat} ->
  (stage : IteratorStage Nat () () Void (const ()) n tape) -> (read : StageRead stage) -> (origin : E) ->
  traceGeneratorMap (IteratorForwardGenerator stage) origin = Just (setEffectTable @{stageNames read} n (stageRow read) origin)
forwardRuns stage@(StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) read origin =
  rewrite stepEffectRuns stage read origin in Refl

0 yieldedRuns : {first, last : W} -> {tape : Transitions first last} -> {n : Nat} ->
  (stage : IteratorStage Nat () () Void (const ()) n tape) -> (read : StageRead stage) -> (birth, origin : E) ->
  traceGeneratorMap (IteratorYieldedGenerator stage birth) origin =
  yieldedInverseEffectMap (stageNames read) (stageKeys read) n (stageSpec read)
    (const (captured (stageKeys read) n (stageSpec read) birth)) origin
yieldedRuns stage@(StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) read birth origin =
  rewrite stepEffectRuns stage read birth in Refl

0 generatorRow : {first, last : W} -> {tape : Transitions first last} -> EdgeReads tape ->
  (n : Nat) -> (g : TraceEffectGenerator Nat () () Void (const ()) n tape) -> RowLaw n (traceGeneratorMap g)
generatorRow reads _ (ActualForwardGenerator before after dict keyDict action tag checked at Refl) =
  totalRowCongruence (\origin => Refl)
    (actualRow (Fired {before} {afterState = after} dict keyDict action tag checked)
      (edgeAt (Fired {before} {afterState = after} dict keyDict action tag checked) reads at))
generatorRow reads n (IteratorForwardGenerator stage) =
  let 0 read = stageRead reads stage in
  totalRowCongruence (forwardRuns stage read) (totalRowWrite (stageNames read) n (const (stageRow read)))
generatorRow reads n (IteratorYieldedGenerator stage birth) =
  let 0 read = stageRead reads stage in
  totalRowCongruence (yieldedRuns stage read birth) (inverseRow (stageNames read) (stageKeys read) n (stageSpec read) birth)

0 monoidRow : {first, last : W} -> {tape : Transitions first last} -> EdgeReads tape ->
  (n : Nat) -> (t : TraceEffectTransformation Nat () () Void (const ()) n tape) -> RowLaw n (runTraceEffectTransformation t)
monoidRow _ n TraceIdentity = totalRowIdentity n
monoidRow reads n (TraceGenerator g) = generatorRow reads n g
monoidRow reads n (TraceCompose second first) = totalRowCompose (monoidRow reads n second) (monoidRow reads n first)

0 capturedUndoAgree : (dict : DecEq Nat) -> (keyDict : DecEq ()) -> (n : Nat) -> (spec : CoeffectSpec ()) ->
  (left, right : LocalState () (const ()) () spec) -> left = right ->
  PartialMapsEquivalent (EffectStateEquivalence keys)
    (yieldedInverseEffectMap dict keyDict n spec (const left))
    (yieldedInverseEffectMap dict keyDict n spec (const right))
capturedUndoAgree dict keyDict n spec _ right Refl =
  effectPartialMapReflexive keys (yieldedInverseEffectMap dict keyDict n spec (const right))

0 stageStable : {first, last : W} -> {tape : Transitions first last} -> {n, m : Nat} ->
  (stage : IteratorStage Nat () () Void (const ()) n tape) -> (read : StageRead stage) ->
  (foreign : PartialEffectMap Nat () (const ()) ()) -> RowLaw m foreign -> Not (n = m) -> (origin : E) ->
  IteratorOutcomeStableUnder keys stage foreign origin
stageStable {n} stage read foreign law distinct origin = case rowResult law origin of
  (moved ** (movedBy, ambientSame, _, rowSame)) =>
    rewrite movedBy in rewrite runs read moved in rewrite runs read origin in
      IteratorSuccessfulYieldsAgree Refl
        (capturedUndoAgree (stageNames read) (stageKeys read) n (stageSpec read)
          (captured (stageKeys read) n (stageSpec read) moved)
          (captured (stageKeys read) n (stageSpec read) origin)
          (captureSame moved ambientSame (rowSame n distinct)))
  where
    0 captureSame : (moved : E) -> effectAmbient moved = effectAmbient origin ->
      effectTables moved n = effectTables origin n ->
      captured (stageKeys read) n (stageSpec read) moved = captured (stageKeys read) n (stageSpec read) origin
    captureSame moved sameWorld sameRow = rewrite sameWorld in rewrite sameRow in Refl

export
0 independentFromReads : {first, last : W} -> {tape : Transitions first last} ->
  EdgeReads tape -> TraceIndependent Nat () () Void (const ()) keys tape
independentFromReads reads = MkTraceIndependent
  (\n, m, distinct, l, r => distinctTotalRowsCommute names keys n m distinct (monoidRow reads n l) (monoidRow reads m r))
  (\n, m, distinct, stage, foreign, origin => stageStable stage (stageRead reads stage)
    (runTraceEffectTransformation foreign) (monoidRow reads m foreign) distinct origin)
