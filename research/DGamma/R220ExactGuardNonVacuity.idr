module DGamma.R220ExactGuardNonVacuity

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP5Def19NativeProvision
import DGamma.CP5Def19OwnedIterations
import DGamma.CP5ExactGuardLegal
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5ExactLicensedSearch
import DGamma.CP5ExactSelectedEffects
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5ExactActivePrograms
import DGamma.CP5ExactEndpointEffects
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalInventory
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5GuardLegalPhysical

import DGamma.CP5L3R60Unload
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP3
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
import DGamma.R220NormalFormSelection
import DGamma.R220NormalFormTape
import DGamma.R220NormalFormWord
import DGamma.R220PairInputCorrespondence
import DGamma.R220PairUnique
import DGamma.Section3Example
import Data.List
import Data.Zippable
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

emptyRows : Rows PairShape
emptyRows = AddRow emptyOwned (AddRow emptyOwned (AddRow emptyOwned
  (AddRow emptyOwned (AddRow emptyOwned (AddRow emptyOwned NoRows)))))

public export
fromWorld : ToyRuntime -> PairGamma
fromWorld ambient = FullState ambient emptyRows (\_ => emptyContext)

public export
encodePairCut : PairState -> PairGamma
encodePairCut = fromWorld . worldState

public export
observeTables : Rows PairShape -> PairFrame -> Nat -> Maybe PairRole -> CoeffectContext ToyKey ToyValue
observeTables rows frame name Nothing = frame name
observeTables rows frame name (Just role) = ownedValues (getRow (roleSlot role) rows)

public export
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

export
0 readFixtureCut : {0 end, cut : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  PairGuardAlphabet source -> ExactPairTape source -> GuardLegalCut pairNames pairKeys source cut ->
  EffectStateRelated pairKeys (projectEffectState @{pairNames} cut) (observePairGamma (encodePairCut cut))
readFixtureCut {cut} alphabet model reached = MkEffectStateRelated Refl
  (\n => trans (pairLegalEmpty alphabet model reached n) (sym (encodedEmpty cut n)))

public export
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

0 fixtureAdvanceRole : {0 actor : Nat} -> {0 tag : RuleTag} -> PairGuardLabel (LAdvance actor) tag -> RegistrarAt actor
fixtureAdvanceRole (PGFinish role) = role

0 fixtureNoUnload : {0 actor : Nat} -> {0 tag : RuleTag} -> PairGuardLabel (LUnload actor) tag -> Void
fixtureNoUnload PGInsert impossible
fixtureNoUnload PGRetire impossible
fixtureNoUnload PGRemove impossible
fixtureNoUnload PGBegin impossible
fixtureNoUnload (PGFinish _) impossible

public export
0 fixturePhysicalRole : {0 end : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  PairGuardAlphabet source -> AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys source ->
  (label : L3R61Forward source) -> RegistrarAt (forwardActor label)
fixturePhysicalRole alphabet aligned label = fixtureAdvanceRole
  (pairCheckedLabel alphabet (snd (locatedPhysicalMove aligned (forwardOccurrence label))))

public export
0 fixturePhysicalStage : {0 end : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  PairGuardAlphabet source -> AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys source ->
  (label : L3R61Forward source) -> PairStage (forwardActor label)
fixturePhysicalStage alphabet aligned label = registrarStageCode (fixturePhysicalRole alphabet aligned label)

0 fixtureAmbientProjection : (state : PairState) -> effectAmbient (projectEffectState @{pairNames} state) = worldState state
fixtureAmbientProjection (MkSystemState world rows) = Refl

public export
0 fixtureForwardIdle : {0 actor : Nat} -> (role : RegistrarAt actor) -> (s : PairGamma) ->
  fst (pairStageEffect actor (registrarStageCode role) s) = s
fixtureForwardIdle RealRegistrar0 s = singletonIdleForward providerTick (roleSlot Registrar0) (Just 0) s
fixtureForwardIdle RealRegistrar4 s = singletonIdleForward providerTick (roleSlot Registrar4) (Just 0) s

0 fixturePhysicalWorld : {0 end : PairState} -> {0 source : Transitions (r213PairCut 0) end} ->
  PairGuardAlphabet source -> ExactPairTape source -> AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys source ->
  (label : L3R61Forward source) -> worldState (actionBeforeState (forwardOccurrence label)) = worldState (actionAfterState (forwardOccurrence label))
fixturePhysicalWorld alphabet model aligned label = case locatedPhysicalMove aligned (forwardOccurrence label) of
  (reached, fired) => pairMoveWorld alphabet model reached fired

public export
0 fixturePhysicalRealization : {end : PairState} -> {source : Transitions (r213PairCut 0) end} ->
  (alphabet : PairGuardAlphabet source) -> ExactPairTape source ->
  (aligned : AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys source) ->
  ExactPhysicalRealization pairNames pairKeys source PairStage pairStageEffect
fixturePhysicalRealization {source} alphabet model aligned = MkExactPhysicalRealization encodePairCut
  (fixturePhysicalStage alphabet aligned) keep frameForward frameUndo
  (\closing, _, _ => void (fixtureNoUnload (pairCheckedLabel alphabet (snd (locatedPhysicalMove aligned (unloadAt closing))))))
  where
    0 keep : {0 before, after : PairState} -> EffectStateRelated pairKeys (projectEffectState @{pairNames} before)
      (projectEffectState @{pairNames} after) -> encodePairCut before = encodePairCut after
    keep {before} {after} frame = cong fromWorld (trans (sym (fixtureAmbientProjection before))
      (trans (ambientExact frame) (fixtureAmbientProjection after)))

    0 frameForward : (label : L3R61Forward source) ->
      letterForward pairStageEffect (exactPhysicalLetter encodePairCut (fixturePhysicalStage alphabet aligned) label)
        (encodePairCut (actionBeforeState (forwardOccurrence label))) = encodePairCut (actionAfterState (forwardOccurrence label))
    frameForward label = trans (fixtureForwardIdle (fixturePhysicalRole alphabet aligned label) (encodePairCut (actionBeforeState (forwardOccurrence label))))
      (cong fromWorld (fixturePhysicalWorld alphabet model aligned label))

    0 frameUndo : (label : L3R61Forward source) ->
      letterInverse pairStageEffect (exactPhysicalLetter encodePairCut (fixturePhysicalStage alphabet aligned) label)
        (encodePairCut (actionAfterState (forwardOccurrence label))) = encodePairCut (actionBeforeState (forwardOccurrence label))
    frameUndo label = trans (registrarInverse (fixturePhysicalRole alphabet aligned label)
      (actionBeforeState (forwardOccurrence label)) (actionAfterState (forwardOccurrence label)))
      (cong fromWorld (sym (fixturePhysicalWorld alphabet model aligned label)))


public export
0 fixturePhysicalObservation : {end : PairState} -> {source : Transitions (r213PairCut 0) end} ->
  (alphabet : PairGuardAlphabet source) -> (model : ExactPairTape source) ->
  (aligned : AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys source) ->
  ExactPhysicalObservation (fixturePhysicalRealization alphabet model aligned)
fixturePhysicalObservation alphabet model aligned = MkExactPhysicalObservation observePairGamma (readFixtureCut alphabet model)
  (\label, owner, _, g => cong (\s => bindings (effectTables (observePairGamma s) owner))
    (fixtureForwardIdle (fixturePhysicalRole alphabet aligned label) g))

0 compareExactFixture :
  {endL, endR : PairState} -> (left : Transitions (r213PairCut 0) endL) -> (right : Transitions (r213PairCut 0) endR) ->
  (inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right) -> ExactSupportInputs r174ProvisionProtocol inputs ->
  PairGuardAlphabet left -> PairGuardAlphabet right -> ExactPairTape left -> ExactPairTape right ->
  ((n : Nat) -> renameForward (currentNameBijection (endpointRenaming inputs)) n = n) ->
  L3R64MappedProjectedCut (currentNameBijection (endpointRenaming inputs))
    (projectEffectState @{pairNames} endL) (projectEffectState @{pairNames} endR)
compareExactFixture left right inputs cap alphL alphR tapeL tapeR names =
  theorem73ExactOriginalEffects left right inputs cap
    (fixturePhysicalRealization alphL tapeL (exactAlignedL cap))
    (fixturePhysicalRealization alphR tapeR (exactAlignedR cap))
    (fixturePhysicalObservation alphL tapeL (exactAlignedL cap))
    (fixturePhysicalObservation alphR tapeR (exactAlignedR cap))
    pairExactIteratorLaws pairExactIteratorLaws
    (\fl, fr, _, _, g => trans (fixtureForwardIdle (fixturePhysicalRole alphL (exactAlignedL cap) fl) g)
      (sym (fixtureForwardIdle (fixturePhysicalRole alphR (exactAlignedR cap) fr) g)))
    Refl (\g => MkL3R64MappedProjectedCut Refl (\n =>
      cong (\owner => bindings (effectTables (observePairGamma g) owner)) (sym (names n))))

||| The actual R214/R220 original effects, proved by the exact Def. 19
||| theorem on their full six-role Γ. No Phase-1 independence is used.
export
0 licensedPairExactOriginalEffects : L3R64MappedProjectedCut (currentNameBijection (endpointRenaming pairInputs))
  (projectEffectState @{pairNames} (r213PairCut 18)) (projectEffectState @{pairNames} (fst r220BAPlan))
licensedPairExactOriginalEffects = case r220ReachedHealth of
  (wf, empty, _, quietAB, goodAB, _, quietBA, goodBA, totalAB, totalBA) =>
    case r220ReachedDiscipline of
      (alignBA, disciplineBA, _) => compareExactFixture pairAB pairBA pairInputs
        (MkExactSupportInputs (licensedAlignment r213PairPlan) alignBA r213PairDiscipline disciplineBA wf empty
          quietAB quietBA goodAB goodBA totalAB totalBA pairUniqueAB pairUniqueBA pairControls)
        pairABAlphabet pairBAAlphabet pairExactAB pairExactBA pairEndpointNamesLiteral

0 alphabetFromActionTags : {0 first, end : PairState} -> (tape : Transitions first end) ->
  All (\tagged => PairGuardLabel (fst tagged) (snd tagged)) (physicalActionTags tape) -> PairGuardAlphabet tape
alphabetFromActionTags NoTransitions [] = PGEnd
alphabetFromActionTags (MoreTransitions _ tail) (tagged :: tags) = PGMore tagged (alphabetFromActionTags tail tags)

export
0 pairNormalAlphabet : PairGuardAlphabet (licensedTrace licensedPairNormalPlan)
pairNormalAlphabet = alphabetFromActionTags (licensedTrace licensedPairNormalPlan)
  (replace {p = All (\tagged => PairGuardLabel (fst tagged) (snd tagged))} (sym licensedPairLabelReadback)
    [PGInsert, PGInsert, PGInsert, PGRetire, PGRemove, PGInsert, PGRetire, PGRemove,
     PGBegin, PGInsert, PGRetire, PGRemove, PGFinish RealRegistrar4,
     PGBegin, PGInsert, PGRetire, PGRemove, PGFinish RealRegistrar0])

export
0 pairExactSeed : ReachedLicensedSeed pairNames pairKeys r174ProvisionProtocol
  (licensedTrace licensedPairNormalPlan) pairEdge pairRank pairLabel pairConcretePermit pairNormalDomain
pairExactSeed = MkReachedLicensedSeed (numberSlotsDistinct 0 (length pairNormalSlots)) Refl pairNormalIDs
  licensedPairPermutation licensedPairChronology licensedPairPlanWord licensedPairPlanTotal Refl Refl licensedPairPlanSafe
  pairApprovedNormalWord

export
0 sameFixtureRetiming : {endL, endR : PairState} ->
  {left : Transitions (r213PairCut 0) endL} -> {right : Transitions (r213PairCut 0) endR} ->
  (al : PairGuardAlphabet left) -> (ar : PairGuardAlphabet right) -> (tl : ExactPairTape left) -> (tr : ExactPairTape right) ->
  (ll : AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys left) ->
  (lr : AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys right) ->
  ExactSelectedRealization (fixturePhysicalRealization al tl ll) (fixturePhysicalRealization ar tr lr)
sameFixtureRetiming al ar tl tr ll lr = MkExactSelectedRealization
  (fixturePhysicalObservation al tl ll) (fixturePhysicalObservation ar tr lr) pairExactIteratorLaws pairExactIteratorLaws
  (\fl, fr, _, _, g => trans (fixtureForwardIdle (fixturePhysicalRole al ll fl) g)
    (sym (fixtureForwardIdle (fixturePhysicalRole ar lr fr) g)))
  Refl (\_ => MkEffectStateRelated Refl (\_ => Refl))

export
0 exactFixtureTapeReadback : {ids : List Nat} -> (found : PairLicensed ids) -> ids = pairNormalIDs ->
  the (end : PairState ** Transitions (r213PairCut 0) end)
    (certifiedFinal (reachedSelectionExecution found) ** certifiedTrace (reachedSelectionExecution found)) =
    (r213PairCut 18 ** licensedTrace licensedPairNormalPlan)
exactFixtureTapeReadback found Refl = reachedWordTraceIdentity
  (wordEvidence (checkedWordRun (nativeGuardWord found))) licensedPairPlanWord

export
0 compareFixtureSelected : (chosen : (end : PairState ** Transitions (r213PairCut 0) end)) ->
  (ids : NativeCandidateIDs pairNames pairKeys (licensedTrace licensedPairNormalPlan) (DPair.snd chosen)) ->
  cursorWordSafe (physicalWordL ids) = True -> cursorWordSafe (physicalWordR ids) = True ->
  quiet @{pairNames} @{pairKeys} (DPair.fst chosen) = True ->
  chosen = (r213PairCut 18 ** licensedTrace licensedPairNormalPlan) ->
  EffectStateRelated pairKeys (projectEffectState @{pairNames} (r213PairCut 18)) (projectEffectState @{pairNames} (DPair.fst chosen))
compareFixtureSelected _ ids safeL safeR quietR Refl = exactSelectedEndpointEffects ids pairUniqueNormal Refl safeL safeR Refl quietR
  (fixturePhysicalRealization pairNormalAlphabet pairExactNormal (wordAligned licensedPairPlanWord))
  (fixturePhysicalRealization pairNormalAlphabet pairExactNormal (wordAligned licensedPairPlanWord))
  (sameFixtureRetiming pairNormalAlphabet pairNormalAlphabet pairExactNormal pairExactNormal
    (wordAligned licensedPairPlanWord) (wordAligned licensedPairPlanWord))

public export
0 PairExactMinimum : Type
PairExactMinimum = (best : PairLeast **
  (selectedWord best = pairNormalIDs,
   EffectStateRelated pairKeys (projectEffectState @{pairNames} (r213PairCut 18))
     (projectEffectState @{pairNames} (certifiedFinal (reachedSelectionExecution (selectedWitness best)))),
   L3R64MappedProjectedCut (currentNameBijection (endpointRenaming pairInputs))
     (projectEffectState @{pairNames} (certifiedFinal (reachedSelectionExecution (selectedWitness best))))
     (projectEffectState @{pairNames} (fst r220BAPlan))))

export
0 changeLeftExactObservation : {rho : NameBijection Nat} -> {original, candidate, right : PairEffects} ->
  EffectStateRelated pairKeys original candidate -> L3R64MappedProjectedCut rho original right ->
  L3R64MappedProjectedCut rho candidate right
changeLeftExactObservation frame mapped = MkL3R64MappedProjectedCut
  (trans (sym (ambientExact frame)) (cutAmbient mapped))
  (\n => trans (sym (tablesExact frame n)) (cutRows mapped n))

export
0 pairExactSeedEmpty : seedEmptyOrigin pairExactSeed = Refl
pairExactSeedEmpty = Refl
