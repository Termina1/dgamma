module DGamma.R220ExactGuardNonVacuity

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP5Def19NativeProvision
import DGamma.CP5Def19OwnedIterations
import DGamma.CP5ExactGuardLegal
import DGamma.CP5GuardLegalIndependent
import DGamma.Effects
import DGamma.Metatheory
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R174O17ProvisionProtocol
import DGamma.R213ProvisionIndependence
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220Def19ExactNonVacuity
import DGamma.R220ExactGuardCuts
import DGamma.R220ExactGuardMonoids
import DGamma.R220OrderFreeInputs
import DGamma.Section3Example
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

emptyRows : Rows PairShape
emptyRows = AddRow emptyOwned (AddRow emptyOwned (AddRow emptyOwned
  (AddRow emptyOwned (AddRow emptyOwned (AddRow emptyOwned NoRows)))))

fromWorld : ToyRuntime -> PairGamma
fromWorld ambient = FullState ambient emptyRows (\_ => emptyContext)

encodePairCut : PairState -> PairGamma
encodePairCut = fromWorld . worldState

observeTables : Rows PairShape -> PairFrame -> Nat -> Maybe PairRole -> CoeffectContext ToyKey ToyValue
observeTables rows frame name Nothing = frame name
observeTables rows frame name (Just role) = ownedValues (getRow (roleSlot role) rows)

observePairGamma : PairGamma -> PairEffects
observePairGamma (FullState ambient owned frame) = MkEffectState ambient (\n => observeTables owned frame n (roleOf n))

0 observeEmptyRows : (n : Nat) -> (slot : Maybe PairRole) ->
  bindings (observeTables emptyRows (\_ => emptyContext) n slot) = []
observeEmptyRows n Nothing = Refl
observeEmptyRows n (Just Registrar0) = Refl
observeEmptyRows n (Just Provider1) = Refl
observeEmptyRows n (Just Provider2) = Refl
observeEmptyRows n (Just Registrar4) = Refl
observeEmptyRows n (Just Provider5) = Refl
observeEmptyRows n (Just Provider6) = Refl

0 encodedEmpty : (s : PairState) -> PairEmptyTables (observePairGamma (encodePairCut s))
encodedEmpty s n = observeEmptyRows n (roleOf n)

0 readFixtureCut : {0 end, cut : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  PairGuardAlphabet source -> ExactPairTape source -> GuardLegalCut pairNames pairKeys source cut ->
  EffectStateRelated pairKeys (projectEffectState @{pairNames} cut) (observePairGamma (encodePairCut cut))
readFixtureCut {cut} alphabet model reached = MkEffectStateRelated Refl
  (\n => trans (pairLegalEmpty alphabet model reached n) (sym (encodedEmpty cut n)))

registrarStageCode : {actor : Nat} -> RegistrarAt actor -> PairStage actor
registrarStageCode RealRegistrar0 = PairStageAt Registrar0 Refl (idleStage (Just 0)) Here
registrarStageCode RealRegistrar4 = PairStageAt Registrar4 Refl (idleStage (Just 0)) Here

fixtureMoveWord : (action : PairAction) -> RuleTag -> Maybe PairFiber -> PairWord (actionOwner action)
fixtureMoveWord (LAdvance 0) LFinishTag _ = ExactForward (registrarStageCode RealRegistrar0)
fixtureMoveWord (LAdvance 4) LFinishTag _ = ExactForward (registrarStageCode RealRegistrar4)
fixtureMoveWord _ _ _ = ExactIdentity

0 dispatchRegistrar : (actor : Nat) -> RegistrarAt actor -> (s : PairState) ->
  runExactIteratorWord (pairStageEffect actor)
    (fixtureMoveWord (LAdvance actor) LFinishTag (lookupFiber @{pairNames} actor (registry s))) (encodePairCut s) = encodePairCut s
dispatchRegistrar 0 RealRegistrar0 s = singletonIdleForward providerTick (roleSlot Registrar0) (Just 0) (encodePairCut s)
dispatchRegistrar 4 RealRegistrar4 s = singletonIdleForward providerTick (roleSlot Registrar4) (Just 0) (encodePairCut s)

0 keepEncodedCut : {0 action : PairAction} -> {0 tag : RuleTag} -> PairGuardLabel action tag ->
  (s : PairState) -> runExactIteratorWord (pairStageEffect (actionOwner action))
    (fixtureMoveWord action tag (lookupFiber @{pairNames} (actionOwner action) (registry s))) (encodePairCut s) = encodePairCut s
keepEncodedCut PGInsert s = Refl
keepEncodedCut PGRetire s = Refl
keepEncodedCut PGRemove s = Refl
keepEncodedCut PGBegin s = Refl
keepEncodedCut (PGFinish {n} registrar) s = dispatchRegistrar n registrar s

0 readFixtureMove : {0 end, before, after : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  {0 action : PairAction} -> {0 tag : RuleTag} -> PairGuardAlphabet source -> ExactPairTape source ->
  GuardLegalCut pairNames pairKeys source before -> GuardLegalMove pairNames pairKeys source action tag before after ->
  runExactIteratorWord (pairStageEffect (actionOwner action))
    (fixtureMoveWord action tag (lookupFiber @{pairNames} (actionOwner action) (registry before)))
    (encodePairCut before) = encodePairCut after
readFixtureMove {before} alphabet model reached move =
  trans (keepEncodedCut (pairCheckedLabel alphabet move) before) (cong fromWorld (pairMoveWorld alphabet model reached move))

0 registrarForward : {0 actor : Nat} -> (role : RegistrarAt actor) -> (s : PairState) ->
  fst (pairStageEffect actor (registrarStageCode role) (encodePairCut s)) = encodePairCut s
registrarForward RealRegistrar0 s = singletonIdleForward providerTick (roleSlot Registrar0) (Just 0) (encodePairCut s)
registrarForward RealRegistrar4 s = singletonIdleForward providerTick (roleSlot Registrar4) (Just 0) (encodePairCut s)

0 registrarInverse : {0 actor : Nat} -> (role : RegistrarAt actor) -> (s, x : PairState) ->
  snd (pairStageEffect actor (registrarStageCode role) (encodePairCut s)) (encodePairCut x) = encodePairCut x
registrarInverse RealRegistrar0 s x = singletonIdleInverse providerTick (roleSlot Registrar0) (Just 0) (encodePairCut s) (encodePairCut x)
registrarInverse RealRegistrar4 s x = singletonIdleInverse providerTick (roleSlot Registrar4) (Just 0) (encodePairCut s) (encodePairCut x)

registrarContinuation : IteratorContinuation ToyKey ToyValue ToyRuntime String
registrarContinuation = MkIteratorContinuation {deps = []} {provision = DGamma.CalculusChecks.toyEmptySpec} []

registrarUndo : Nat -> PartialEffectMap Nat ToyKey ToyValue ToyRuntime
registrarUndo actor = yieldedInverseEffectMap pairNames pairKeys actor DGamma.CalculusChecks.toyEmptySpec id

0 observeRegistrarYield : (actor : Nat) -> (s : PairEffects) ->
  iteratorStageOutcomeComponentData pairNames pairKeys actor r174ProvisionParent EmptyView r174ProvisionParentStep [] s =
  Just (IteratorYielded (setEffectTable @{pairNames} actor emptyContext s) (registrarUndo actor) registrarContinuation)
observeRegistrarYield actor (MkEffectState ambient tables) =
  rewrite noOwnedValues (restrictOwnedPreservingOrder @{pairKeys} DGamma.CalculusChecks.toyEmptySpec (tables actor)) in Refl

0 observeRegistrarUndo : (actor : Nat) -> (x : PairEffects) ->
  registrarUndo actor x = Just (setEffectTable @{pairNames} actor emptyContext x)
observeRegistrarUndo actor (MkEffectState ambient tables) =
  rewrite noOwnedValues (restrictOwnedPreservingOrder @{pairKeys} DGamma.CalculusChecks.toyEmptySpec (tables actor)) in Refl

0 readEmptyRegistrar : {0 end, cut : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  (actor : Nat) -> PairGuardAlphabet source -> ExactPairTape source -> GuardLegalCut pairNames pairKeys source cut ->
  EffectStateRelated pairKeys (setEffectTable @{pairNames} actor emptyContext (projectEffectState @{pairNames} cut))
    (observePairGamma (encodePairCut cut))
readEmptyRegistrar {cut} actor alphabet model reached = MkEffectStateRelated Refl
  (\n => trans (clearEmptyTables actor (projectEffectState @{pairNames} cut) (pairLegalEmpty alphabet model reached) n)
    (sym (encodedEmpty cut n)))

0 readRegistrarYieldAt : {0 end, o, x : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  (actor : Nat) -> (role : RegistrarAt actor) -> PairGuardAlphabet source -> ExactPairTape source ->
  GuardLegalCut pairNames pairKeys source o -> GuardLegalCut pairNames pairKeys source x ->
  ExactYieldAt pairKeys (projectEffectState @{pairNames} x)
    (observePairGamma (fst (pairStageEffect actor (registrarStageCode role) (encodePairCut o))))
    (observePairGamma (snd (pairStageEffect actor (registrarStageCode role) (encodePairCut o)) (encodePairCut x)))
    registrarContinuation
    (iteratorStageOutcomeComponentData pairNames pairKeys actor r174ProvisionParent EmptyView r174ProvisionParentStep []
      (projectEffectState @{pairNames} o))
readRegistrarYieldAt {o} {x} actor role alphabet model origin probe =
  rewrite observeRegistrarYield actor (projectEffectState @{pairNames} o) in
  rewrite registrarForward role o in rewrite registrarInverse role o x in
  ReadExactYield (readEmptyRegistrar actor alphabet model origin)
    (observeRegistrarUndo actor (projectEffectState @{pairNames} x)) (readEmptyRegistrar actor alphabet model probe)

0 readFixtureCursors : {0 end : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  PairGuardAlphabet source -> ExactPairTape source ->
  {0 s, t, probe, advanced, advancedMoved : PairState} ->
  {0 actor : Nat} -> {0 component : PairComponent} ->
  {0 view : View Nat (dependencies (componentDependencies component))} ->
  {0 step : StepEffect ToyKey ToyValue ToyRuntime String
    (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {0 tail : List (StepEffect ToyKey ToyValue ToyRuntime String
    (dependencies (componentDependencies component)) (componentProvisions component))} -> {0 tag : RuleTag} ->
  GuardLegalCut pairNames pairKeys source s -> GuardLegalCut pairNames pairKeys source t ->
  GuardLegalCut pairNames pairKeys source probe ->
  GuardLegalMove pairNames pairKeys source (LAdvance actor) tag s advanced ->
  GuardLegalMove pairNames pairKeys source (LAdvance actor) tag t advancedMoved ->
  GuardLiveCursor pairNames actor component view step tail s ->
  GuardLiveCursor pairNames actor component view step tail t ->
  (selected : PairStage actor **
    (ExactYieldAt pairKeys (projectEffectState @{pairNames} probe)
      (observePairGamma (fst (pairStageEffect actor selected (encodePairCut s))))
      (observePairGamma (snd (pairStageEffect actor selected (encodePairCut s)) (encodePairCut probe)))
      (MkIteratorContinuation tail)
      (iteratorStageOutcomeComponentData pairNames pairKeys actor component view step tail (projectEffectState @{pairNames} s)),
     ExactYieldAt pairKeys (projectEffectState @{pairNames} probe)
      (observePairGamma (fst (pairStageEffect actor selected (encodePairCut t))))
      (observePairGamma (snd (pairStageEffect actor selected (encodePairCut t)) (encodePairCut probe)))
      (MkIteratorContinuation tail)
      (iteratorStageOutcomeComponentData pairNames pairKeys actor component view step tail (projectEffectState @{pairNames} t))))
readFixtureCursors {actor} {s} {advanced} alphabet model reached moved probe
    originStep@(CheckedGuardMove _ checked) _ live _ =
  case pairCheckedLabel alphabet originStep of
    PGFinish role =>
      case pairLiveRegistrarShape
          (pairCheckedFinishCursor model actor role s advanced reached (pairLegalCursors alphabet reached) checked) live of
        RealRegistrarStage => (registrarStageCode role **
          (readRegistrarYieldAt actor role alphabet model reached probe,
           readRegistrarYieldAt actor role alphabet model moved probe))

||| The complete Γ representation is exact at every guard-legal reached
||| cut. The exact test uses the real progressing registrar generator,
||| not a replacement of the family by two identity effects.
export
0 fixtureGuardRealization : {0 end : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  PairGuardAlphabet source -> ExactPairTape source ->
  ExactGuardRealization pairNames pairKeys source PairStage pairStageEffect
fixtureGuardRealization alphabet model = MkExactGuardRealization encodePairCut observePairGamma fixtureMoveWord
  (readFixtureCut alphabet model) (readFixtureMove alphabet model) (readFixtureCursors alphabet model)

export
0 pairABGuardLegal : GuardLegalIndependent pairNames pairKeys pairAB
pairABGuardLegal = exactDef19GuardLegal (fixtureGuardRealization pairABAlphabet pairExactAB) pairExactIteratorLaws

export
0 pairBAGuardLegal : GuardLegalIndependent pairNames pairKeys pairBA
pairBAGuardLegal = exactDef19GuardLegal (fixtureGuardRealization pairBAAlphabet pairExactBA) pairExactIteratorLaws

||| B′ non-vacuity on the literal R214/R220 eighteen-edge tapes. This uses
||| the exact Def. 19 bridge, not either phase-one independence certificate.
export
0 licensedPairGuardLegalIndependent :
  (GuardLegalIndependent pairNames pairKeys pairAB, GuardLegalIndependent pairNames pairKeys pairBA)
licensedPairGuardLegalIndependent = (pairABGuardLegal, pairBAGuardLegal)
