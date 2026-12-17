module DGamma.Section3MediatedIndependence

import Decidable.Equality
import DGamma.Core
import DGamma.Coeffects
import DGamma.Unified
import DGamma.Section3DistinctKeys
import DGamma.Section3PartialAlgebra
import DGamma.Section3KeyedRespect
import DGamma.Section3Branching
import DGamma.Section3Mediated
import DGamma.Section3MediatedReach

%default total

CrossStages : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> Mediated suite -> Mediated suite -> Type
CrossStages keyEq suite p q =
  (left,right : KeyOpCode suite) -> Occurs suite left p -> Occurs suite right q ->
  LiftedOperationsIndependent keyEq suite left right

0 reverseIndependent : (eq : Equivalence s) -> {0 l,r : PartialEffFn s} ->
  PartialEffectIndependent eq l r -> PartialEffectIndependent eq r l
reverseIndependent eq both = MkPartialEffectIndependent
  (\rt,lt => commuteSym eq (partialEffectsCommute both lt rt))
  (partialRightYieldStable both) (partialLeftYieldStable both)

0 reverseLifted : {key : Type} -> {value : key -> Type} -> {keyEq : DecEq key} ->
  {suite : KeyedOperationSuite key value} -> {left,right : KeyOpCode suite} ->
  LiftedOperationsIndependent keyEq suite left right ->
  LiftedOperationsIndependent keyEq suite right left
reverseLifted {keyEq} {suite} both = MkLiftedOperationsIndependent
  (\r,l => reverseIndependent (observations keyEq suite) (liftedIndependent both l r))
  (\r,l => rightLiftedOutcomeStable both l r)
  (\r,l => leftLiftedOutcomeStable both l r)

0 reverseCross : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (p,q : Mediated suite) ->
  CrossStages keyEq suite p q -> CrossStages keyEq suite q p
reverseCross keyEq suite p q both r l rq lp = reverseLifted (both l r lp rq)

0 stageYieldAt : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  (arg : KeyArgument suite op) -> (f : PartialMap (CoeffectContext key value)) ->
  (x, y : CoeffectContext key value) -> f x = Just y ->
  LiftedOutcomeStableUnder @{keyEq} suite op arg f x ->
  LiftedOutcomeAgreement (CoeffectContext key value) (observations keyEq suite)
    (observe keyEq suite op arg x) (observe keyEq suite op arg y)
stageYieldAt keyEq suite op arg f x y ran stable with (f x)
  stageYieldAt keyEq suite op arg f x y Refl stable | Nothing impossible
  stageYieldAt keyEq suite op arg f x y Refl stable | Just y = stable

0 stageForwardView : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  (arg : KeyArgument suite op) -> (x : CoeffectContext key value) ->
  forwardResult (forgetOutcome (observe keyEq suite op arg x)) =
  partialEffGeneratorMap {eff = keyedPartialEff @{keyEq} suite op arg} PartialEffForward x
stageForwardView keyEq suite op arg x =
  rewrite sym (observeEffect keyEq suite op arg x) in
  sym (generatorForward (keyedPartialEff @{keyEq} suite op arg) x)

0 stageUndoView : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  (arg : KeyArgument suite op) -> (origin,x : CoeffectContext key value) ->
  undoResult (forgetOutcome (observe keyEq suite op arg origin)) x =
  partialEffGeneratorMap {eff = keyedPartialEff @{keyEq} suite op arg} (PartialEffYielded origin) x
stageUndoView keyEq suite op arg origin x =
  rewrite sym (observeEffect keyEq suite op arg origin) in
  sym (generatorUndo (keyedPartialEff @{keyEq} suite op arg) origin x)

0 stageLawFromGenerators : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  (arg : KeyArgument suite op) -> (foreign : PartialMap (CoeffectContext key value)) ->
  ((g : PartialEffGenerator (CoeffectContext key value) (keyedPartialEff @{keyEq} suite op arg)) ->
    PartialCommute (observations keyEq suite) (partialEffGeneratorMap g) foreign) ->
  Sends (\x,y => LiftedOutcomeAgreement (CoeffectContext key value) (observations keyEq suite)
    (observe keyEq suite op arg x) (observe keyEq suite op arg y)) foreign ->
  StageLaw (observations keyEq suite) (observe keyEq suite op arg) foreign
stageLawFromGenerators keyEq suite op arg foreign comm agree =
  stageLawFromCommute (observations keyEq suite) (observe keyEq suite op arg) foreign
    (\x => observeRespects keyEq suite op arg (tableRelatedRefl @{keyEq} (keyEquivalences suite) x))
    (commuteVia (observations keyEq suite) _ _ foreign (stageForwardView keyEq suite op arg)
      (comm PartialEffForward)) agree
    (\origin => commuteVia (observations keyEq suite) _ _ foreign
      (stageUndoView keyEq suite op arg origin) (comm (PartialEffYielded origin)))

0 stagePairLaw : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (left,right : KeyOpCode suite) ->
  LiftedOperationsIndependent keyEq suite left right ->
  (l : KeyArgument suite left) -> (r : KeyArgument suite right) ->
  (g : PartialEffGenerator (CoeffectContext key value) (keyedPartialEff @{keyEq} suite right r)) ->
  StageLaw (observations keyEq suite) (observe keyEq suite left l) (partialEffGeneratorMap g)
stagePairLaw keyEq suite left right both l r g =
  stageLawFromGenerators keyEq suite left l (partialEffGeneratorMap g)
    (\h => partialEffectsCommute (liftedIndependent both l r)
      (PartialEffGeneratorT h) (PartialEffGeneratorT g))
    (\x,y,step => stageYieldAt keyEq suite left l (partialEffGeneratorMap g) x y step
      (leftLiftedOutcomeStable both l r (PartialEffGeneratorT g) x))

0 outcomeRefl : (eq : Equivalence s) -> {0 r : Maybe (s, PartialMap s, o)} ->
  OperationResultsRelated eq r r -> LiftedOutcomeAgreement s eq r r
outcomeRefl eq ResultsUndefined = LiftedOutcomesUndefined
outcomeRefl eq (ResultsDefined _ _ uv) = LiftedOutcomesAgree Refl (relatedImpliesEquivalent eq uv)

0 outcomeTrans : (eq : Equivalence s) -> {0 l,m,r : Maybe (s, PartialMap s, o)} ->
  LiftedOutcomeAgreement s eq l m -> LiftedOutcomeAgreement s eq m r ->
  LiftedOutcomeAgreement s eq l r
outcomeTrans eq LiftedOutcomesUndefined LiftedOutcomesUndefined = LiftedOutcomesUndefined
outcomeTrans eq (LiftedOutcomesAgree a uv) (LiftedOutcomesAgree b vw) =
  LiftedOutcomesAgree (trans a b) (\x => partialTrans eq (uv x) (vw x))

OutcomeAt : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (op : KeyOpCode suite) ->
  KeyArgument suite op -> CoeffectContext key value -> CoeffectContext key value -> Type
OutcomeAt {key} {value} keyEq suite op arg x y =
  LiftedOutcomeAgreement (CoeffectContext key value) (observations keyEq suite)
    (observe keyEq suite op arg x) (observe keyEq suite op arg y)

||| Read each successful application of a foreign program generator at its
||| actual probe. Each reached atom preserves the local outcome and inverse.
0 stageStableProgram : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (p : Mediated suite) ->
  (own : KeyOpCode suite) -> (arg : KeyArgument suite own) ->
  ((op : KeyOpCode suite) -> Occurs suite op p -> LiftedOperationsIndependent keyEq suite own op) ->
  (g : PartialEffGenerator (CoeffectContext key value) (runMediated @{keyEq} suite p)) ->
  Sends (OutcomeAt keyEq suite own arg) (partialEffGeneratorMap g)
stageStableProgram {key} {value} keyEq suite p own arg independent g =
  sendsGenerator (OutcomeAt keyEq suite own arg) (runMediated @{keyEq} suite p)
    (mediatedSends keyEq suite p (OutcomeAt keyEq suite own arg) sameRefl
      (\lm,mr => outcomeTrans (observations keyEq suite) lm mr) stageSends) g
  where

  0 sameRefl : (x : CoeffectContext key value) -> OutcomeAt keyEq suite own arg x x
  sameRefl x = outcomeRefl (observations keyEq suite) (observeRespects keyEq suite own arg
    (tableRelatedRefl @{keyEq} (keyEquivalences suite) x))

  0 stageSends : (op : KeyOpCode suite) -> (a : KeyArgument suite op) -> Occurs suite op p ->
    EffectSends (OutcomeAt keyEq suite own arg) (\x => forgetOutcome (observe keyEq suite op a x))
  stageSends op a seen = MkEffectSends
    (\x,y,ran => genStable PartialEffForward x y
      (trans (sym (stageForwardView keyEq suite op a x)) ran))
    (\origin,x,y,ran => genStable (PartialEffYielded origin) x y
      (trans (sym (stageUndoView keyEq suite op a origin x)) ran))
    where
    0 genStable : (h : PartialEffGenerator (CoeffectContext key value)
      (keyedPartialEff @{keyEq} suite op a)) -> Sends (OutcomeAt keyEq suite own arg) (partialEffGeneratorMap h)
    genStable h x y ran = stageYieldAt keyEq suite own arg (partialEffGeneratorMap h) x y ran
      (leftLiftedOutcomeStable (independent op seen) arg a (PartialEffGeneratorT h) x)

0 programAgainstStage : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (p : Mediated suite) ->
  (foreign : KeyOpCode suite) -> (farg : KeyArgument suite foreign) ->
  ((op : KeyOpCode suite) -> Occurs suite op p -> LiftedOperationsIndependent keyEq suite op foreign) ->
  (g : PartialEffGenerator (CoeffectContext key value) (keyedPartialEff @{keyEq} suite foreign farg)) ->
  EffectLaw (observations keyEq suite) (runMediated @{keyEq} suite p) (partialEffGeneratorMap g)
programAgainstStage keyEq suite p foreign farg separate g =
  mediatedLaw keyEq suite p (partialEffGeneratorMap g)
    (\op, arg, seen => stagePairLaw keyEq suite op foreign (separate op seen) arg farg g)

0 programAgainstProgram : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (p,q : Mediated suite) ->
  CrossStages keyEq suite p q ->
  (g : PartialEffGenerator (CoeffectContext key value) (runMediated @{keyEq} suite q)) ->
  EffectLaw (observations keyEq suite) (runMediated @{keyEq} suite p) (partialEffGeneratorMap g)
programAgainstProgram {key} {value} keyEq suite p q cross g =
  mediatedLaw keyEq suite p (partialEffGeneratorMap g) law
  where
  0 law : (op : KeyOpCode suite) -> (arg : KeyArgument suite op) -> Occurs suite op p ->
    StageLaw (observations keyEq suite) (observe keyEq suite op arg) (partialEffGeneratorMap g)
  law op arg here = stageLawFromGenerators keyEq suite op arg (partialEffGeneratorMap g)
    (\h => commuteSym (observations keyEq suite)
      (lawCommutes (observations keyEq suite) (runMediated @{keyEq} suite q) (partialEffGeneratorMap h)
        (programAgainstStage keyEq suite q op arg (\r,seen => reverseLifted (cross op r here seen)) h)
        g))
    (stageStableProgram keyEq suite q op arg (\r,seen => cross op r here seen) g)

EffectYieldAt : {s : Type} -> (eq : Equivalence s) -> PartialEffFn s -> s -> s -> Type
EffectYieldAt {s} eq eff x y = PartialEffectYieldAgreement s eq (eff x) (eff y)

0 effectYieldRefl : (eq : Equivalence s) -> {0 r : Maybe (s, PartialMap s)} ->
  EffectRelated eq r r -> PartialEffectYieldAgreement s eq r r
effectYieldRefl eq EffectUndefined = PartialEffectBothUndefined
effectYieldRefl eq (EffectDefined _ uv) = PartialEffectYieldsAgree (relatedImpliesEquivalent eq uv)

0 effectYieldTrans : (eq : Equivalence s) -> {0 l,m,r : Maybe (s, PartialMap s)} ->
  PartialEffectYieldAgreement s eq l m -> PartialEffectYieldAgreement s eq m r ->
  PartialEffectYieldAgreement s eq l r
effectYieldTrans eq PartialEffectBothUndefined PartialEffectBothUndefined = PartialEffectBothUndefined
effectYieldTrans eq (PartialEffectYieldsAgree uv) (PartialEffectYieldsAgree vw) =
  PartialEffectYieldsAgree (\x => partialTrans eq (uv x) (vw x))

0 yieldWhenReached : (eq : Equivalence s) -> (eff : PartialEffFn s) -> (f : PartialMap s) ->
  Sends (EffectYieldAt eq eff) f -> (x : s) -> PartialEffectYieldStableUnder eq eff f x
yieldWhenReached eq eff f sends x with (f x) proof step
  _ | Nothing = ()
  _ | Just y = sends x y step

0 lawStable : (eq : Equivalence s) -> (eff,other : PartialEffFn s) -> EffectRespects eq eff ->
  ((g : PartialEffGenerator s other) -> EffectLaw eq eff (partialEffGeneratorMap g)) ->
  (t : PartialEffTransformation s other) -> (x : s) ->
  PartialEffectYieldStableUnder eq eff (runPartialEffTransformation t) x
lawStable eq eff other resp law t = yieldWhenReached eq eff (runPartialEffTransformation t)
  (sendsTransformation (EffectYieldAt eq eff) (\x => effectYieldRefl eq (resp (reflexive eq x)))
    (\lm,mr => effectYieldTrans eq lm mr) other
    (\g,x,y,ran => moveYields eq (effectMoved (law g) x y ran)) t)

generatorLawsIndependent : (eq : Equivalence s) -> (l,r : PartialEffFn s) ->
  (0 rl : EffectRespects eq l) -> (0 rr : EffectRespects eq r) ->
  (0 lawLR : (g : PartialEffGenerator s r) -> EffectLaw eq l (partialEffGeneratorMap g)) ->
  (0 lawRL : (g : PartialEffGenerator s l) -> EffectLaw eq r (partialEffGeneratorMap g)) ->
  PartialEffectIndependent eq l r
generatorLawsIndependent eq l r rl rr lawLR lawRL = MkPartialEffectIndependent
  (\lt,rt => transformationsCommuteWith eq l rl (runPartialEffTransformation rt)
    (\lg => commuteSym eq (transformationsCommuteWith eq r rr (partialEffGeneratorMap lg)
      (\rg => commuteSym eq (lawCommutes eq l (partialEffGeneratorMap rg) (lawLR rg) lg)) rt)) lt)
  (lawStable eq l r rl lawLR) (lawStable eq r l rr lawRL)

programsIndependent : {key : Type} -> {value : key -> Type} -> (keyEq : DecEq key) ->
  (suite : KeyedOperationSuite key value) -> (p,q : Mediated suite) ->
  (0 cross : CrossStages keyEq suite p q) ->
  PartialEffectIndependent (observations keyEq suite)
    (runMediated @{keyEq} suite p) (runMediated @{keyEq} suite q)
programsIndependent keyEq suite p q cross =
  generatorLawsIndependent (observations keyEq suite) (runMediated @{keyEq} suite p)
    (runMediated @{keyEq} suite q) (mediatedRespects keyEq suite p) (mediatedRespects keyEq suite q)
    (programAgainstProgram keyEq suite p q cross)
    (programAgainstProgram keyEq suite q p (reverseCross keyEq suite p q cross))

0 sharedStageLaws : {key : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (suite : KeyedOperationSuite key value) -> (p,q : Mediated suite) ->
  sharedKeysCommutative keyEq suite p q -> CrossStages keyEq suite p q
sharedStageLaws keyEq suite p q shared l r lp rq
    with (decEq @{keyEq} (operationKey suite l) (operationKey suite r))
  _ | No apart = theorem40DistinctKeysIndependent keyEq suite l r apart
  _ | Yes same = shared (operationKey suite l) (MkProgramUsesKey l lp Refl)
    (MkProgramUsesKey r rq (sym same)) l r Refl (sym same)

||| Theorem 42 (paper lines 1056–1073). Stage laws use Theorem 40 across keys
||| and the interface-wide premise at a shared key. The continuation inductions
||| prove the generator squares before Lemma 18 extends them to monoid words.
export
theorem42MediatedIndependence : {key : Type} -> {value : key -> Type} ->
  MediatedIndependenceTheorem key value
theorem42MediatedIndependence keyEq suite p q shared =
  programsIndependent keyEq suite p q (sharedStageLaws keyEq suite p q shared)
