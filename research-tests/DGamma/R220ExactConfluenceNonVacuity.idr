module DGamma.R220ExactConfluenceNonVacuity

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP5Def19NativeProvision
import DGamma.CP5Def19OwnedIterations
import DGamma.CP4TerminalRecovery
import DGamma.CP5ExactRetainedAccumulator
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactActivePrograms
import DGamma.CP5ExactEndpointEffects
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalInventory
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5ExactPhysicalUndo

import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactUndoReadback
import DGamma.CP5GuardLegalPhysical
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R60EpisodeOrigin

import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5Theorem73Exact
import DGamma.CP5Theorem73Reached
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
import DGamma.R220ExactGuardNonVacuity
import DGamma.R220ExactGuardCuts
import DGamma.R220ExactGuardMonoids
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.R220PairUnique
import DGamma.Section3Example
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off


0 fixtureInverseIdle : {0 actor : Nat} -> (role : RegistrarAt actor) -> (s, x : PairGamma) ->
  snd (pairStageEffect actor (registrarStageCode role) s) x = x
fixtureInverseIdle RealRegistrar0 s x = singletonIdleInverse providerTick (roleSlot Registrar0) (Just 0) s x
fixtureInverseIdle RealRegistrar4 s x = singletonIdleInverse providerTick (roleSlot Registrar4) (Just 0) s x

nameEqOf : {0 before, after : PairState} -> Transition before after -> DecEq Nat
nameEqOf (Fired ne _ _ _ _) = ne

0 fixtureOccurrenceNameEq : {0 end : PairState} -> {0 tape : Transitions (r213PairCut 0) end} ->
  AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys tape ->
  {0 action : PairAction} -> (at : LocatedActionOccurrence action tape) -> nameEqOf (locatedTransition at) = pairNames
fixtureOccurrenceNameEq aligned (MkLocatedActionOccurrence _ _ pre step post actionExact split) =
  case alignedAppendSplit pre (MoreTransitions step post)
    (replace {p = AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys} (sym split) aligned) of
    (_, AlignedStep _ _ _ _ _) => Refl

export
0 fixtureLabelShape : {0 end : PairState} -> {0 tape : Transitions (r213PairCut 0) end} ->
  PairGuardAlphabet tape -> ExactPairTape tape -> AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys tape ->
  (label : L3R61Forward tape) -> RegistrarStageShape (forwardComponent label) (forwardView label) (forwardStep label) (forwardRest label)
fixtureLabelShape alphabet modeled aligned (MkL3R61Forward ne ke actor component view step rest at accum capture _) =
  case locatedPhysicalMove aligned at of
    (reached, firing@(CheckedGuardMove _ checked)) =>
      shape alphabet modeled reached (pairCheckedLabel alphabet firing) checked (live aligned at capture)
  where
    0 shape : {0 end : PairState} -> {0 tape : Transitions (r213PairCut 0) end} ->
      {0 cut, after : PairState} -> {0 tag : RuleTag} ->
      (alphabetAt : PairGuardAlphabet tape) -> (modelAt : ExactPairTape tape) ->
      GuardLegalCut pairNames pairKeys tape cut -> PairGuardLabel (LAdvance actor) tag ->
      checkedApplyAction @{pairNames} @{pairKeys} (LAdvance actor) cut = Just (tag, after) ->
      GuardLiveCursor pairNames actor component view step rest cut -> RegistrarStageShape component view step rest
    shape {cut} {after} alphabetAt modelAt reached (PGFinish role) checked current = pairLiveRegistrarShape
      (pairCheckedFinishCursor modelAt actor role cut after reached (pairLegalCursors alphabetAt reached) checked) current
    0 live : {0 end : PairState} -> {0 tape : Transitions (r213PairCut 0) end} ->
      AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys tape ->
      (located : LocatedActionOccurrence (LAdvance actor) tape) ->
      L3R61Capture ne ke actor located component view step rest accum ->
      GuardLiveCursor pairNames actor component view step rest (actionBeforeState located)
    live aligned located (L3R61Matched _ _ _ _ _ _ _ _ _ native) =
      case trans (sym (cong nameEqOf (nativeEdgeExact native))) (fixtureOccurrenceNameEq aligned located) of
        Refl => GuardCursorAt (nativeSource native)
    live aligned located (L3R61Landing _ _ _ _ _ _ _ _ _ native exact) =
      case trans (sym (cong nameEqOf exact)) (fixtureOccurrenceNameEq aligned located) of
        Refl => GuardCursorAt (landingSource native)

0 registrarNativeInverse : {0 ne : DecEq Nat} -> {0 ke : DecEq ToyKey} -> {0 origin : PairState} ->
  {0 table : OwnedTable ToyKey ToyValue DGamma.CalculusChecks.toyEmptySpec} ->
  (yielded : L3R48StageYield ne ke origin r174ProvisionParent table EmptyView r174ProvisionParentStep) ->
  stageInverse yielded = id
registrarNativeInverse (MkL3R48StageYield NoDepValues _ _ _ Refl) = Refl

0 fixtureCaptureInverse : {0 end : PairState} -> {0 tape : Transitions (r213PairCut 0) end} ->
  (label : L3R61Forward tape) ->
  RegistrarStageShape (forwardComponent label) (forwardView label) (forwardStep label) (forwardRest label) ->
  snd (l3r61Evaluated label) = id
fixtureCaptureInverse (MkL3R61Forward ne ke actor component view step rest at prior capture stamp) shape =
  inspect component view step rest at prior capture stamp shape
  where
    0 inspect : (c : PairComponent) -> (v : View Nat (dependencies (componentDependencies c))) ->
      (head : StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c)) ->
      (tail : List (StepEffect ToyKey ToyValue ToyRuntime String (dependencies (componentDependencies c)) (componentProvisions c))) ->
      (origin : LocatedActionOccurrence (LAdvance actor) tape) ->
      (saved : LocalState ToyKey ToyValue ToyRuntime (componentProvisions c) -> LocalState ToyKey ToyValue ToyRuntime (componentProvisions c)) ->
      (got : L3R61Capture ne ke actor origin c v head tail saved) ->
      (history : L3R60EpisodeOrigin ne ke actor tape (beforeActionOccurrence origin)) ->
      RegistrarStageShape c v head tail ->
      snd (l3r61Evaluated (MkL3R61Forward ne ke actor c v head tail origin saved got history)) = id
    inspect _ (ProviderView _ _) _ _ _ _ _ _ RealRegistrarStage impossible
    inspect _ EmptyView _ _ origin saved got history RealRegistrarStage = exact origin saved got history
      where
        0 exact : (origin : LocatedActionOccurrence (LAdvance actor) tape) ->
          (saved : LocalState ToyKey ToyValue ToyRuntime DGamma.CalculusChecks.toyEmptySpec ->
            LocalState ToyKey ToyValue ToyRuntime DGamma.CalculusChecks.toyEmptySpec) ->
          (got : L3R61Capture ne ke actor origin r174ProvisionParent EmptyView r174ProvisionParentStep [] saved) ->
          (history : L3R60EpisodeOrigin ne ke actor tape (beforeActionOccurrence origin)) ->
          snd (l3r61Evaluated (MkL3R61Forward ne ke actor r174ProvisionParent EmptyView r174ProvisionParentStep [] origin saved got history)) = id
        exact _ _ (L3R61Matched _ _ _ _ _ _ _ _ _ native) _ = registrarNativeInverse (nativeEvaluation native)
        exact _ _ (L3R61Landing _ _ _ _ _ _ _ _ _ native _) _ = registrarNativeInverse (landingYield native)

fixtureDecodeUndo : Nat -> (p : CoeffectSpec ToyKey) -> PairGamma -> LocalState ToyKey ToyValue ToyRuntime p
fixtureDecodeUndo actor p g = MkLocalState (effectAmbient (observePairGamma g))
  (restrictOwnedPreservingOrder @{pairKeys} p (effectTables (observePairGamma g) actor))

0 fixturePaperInverse : {0 end : PairState} -> {0 tape : Transitions (r213PairCut 0) end} ->
  (alphabet : PairGuardAlphabet tape) -> (aligned : AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys tape) ->
  (label : L3R61Forward tape) -> (g : PairGamma) ->
  letterInverse pairStageEffect (exactPhysicalLetter encodePairCut (fixturePhysicalStage alphabet aligned) label) g = g
fixturePaperInverse alphabet aligned label g = fixtureInverseIdle (fixturePhysicalRole alphabet aligned label)
  (encodePairCut (actionBeforeState (forwardOccurrence label))) g

export
0 fixtureUndoReadback : {end : PairState} -> {tape : Transitions (r213PairCut 0) end} ->
  (alphabet : PairGuardAlphabet tape) -> (modeled : ExactPairTape tape) ->
  (aligned : AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys tape) ->
  ExactUndoReadback (fixturePhysicalRealization alphabet modeled aligned)
fixtureUndoReadback {tape} alphabet modeled aligned = MkExactUndoReadback fixtureDecodeUndo readUndo
  where
    0 readUndo : (label : L3R61Forward tape) -> (g : PairGamma) ->
      normalizeLocal @{pairKeys} (componentProvisions (forwardComponent label))
        (snd (l3r61Evaluated label) (normalizeLocal @{pairKeys} (componentProvisions (forwardComponent label))
          (fixtureDecodeUndo (forwardActor label) (componentProvisions (forwardComponent label)) g))) =
      normalizeLocal @{pairKeys} (componentProvisions (forwardComponent label))
        (fixtureDecodeUndo (forwardActor label) (componentProvisions (forwardComponent label))
          (letterInverse pairStageEffect (exactPhysicalLetter encodePairCut (fixturePhysicalStage alphabet aligned) label) g))
    readUndo label g = trans (cong (\undo => normalizeLocal @{pairKeys} (componentProvisions (forwardComponent label))
        (undo (normalizeLocal @{pairKeys} (componentProvisions (forwardComponent label))
          (fixtureDecodeUndo (forwardActor label) (componentProvisions (forwardComponent label)) g))))
      (fixtureCaptureInverse label (fixtureLabelShape alphabet modeled aligned label)))
      (trans (normalizeLocalIdempotent @{pairKeys} (componentProvisions (forwardComponent label))
        (fixtureDecodeUndo (forwardActor label) (componentProvisions (forwardComponent label)) g))
        (cong (normalizeLocal @{pairKeys} (componentProvisions (forwardComponent label)) .
          fixtureDecodeUndo (forwardActor label) (componentProvisions (forwardComponent label)))
          (sym (fixturePaperInverse alphabet aligned label g))))

export
0 fixtureUndoDecoder : {end : PairState} -> {tape : Transitions (r213PairCut 0) end} ->
  (alphabet : PairGuardAlphabet tape) -> (model : ExactPairTape tape) ->
  (aligned : AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys tape) ->
  (actor : Nat) -> (p : CoeffectSpec ToyKey) -> (g : PairGamma) ->
  decodeUndoLocal (fixtureUndoReadback alphabet model aligned) actor p g = MkLocalState (effectAmbient (observePairGamma g))
    (restrictOwnedPreservingOrder @{pairKeys} p (effectTables (observePairGamma g) actor))
fixtureUndoDecoder _ _ _ _ _ _ = Refl

fixtureFinishedRegistrar : PairFiber
fixtureFinishedRegistrar = setFiberRuntime (freshFiber r174ProvisionParent Root)
  (restrictOwnedPreservingOrder @{pairKeys} DGamma.CalculusChecks.toyEmptySpec emptyContext)
  (Active (pushLocalUndo @{pairKeys} DGamma.CalculusChecks.toyEmptySpec id id) EmptyView)

fixtureFinishedEntries : List (Binding Nat (FiberAt Nat ToyKey ToyValue ToyRuntime String))
fixtureFinishedEntries = [Bind 0 fixtureFinishedRegistrar, Bind 4 fixtureFinishedRegistrar]

0 fixtureFinishedAB : registryFibers {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String}
  (registry (r213PairCut 18)) = fixtureFinishedEntries
fixtureFinishedAB = Refl

0 fixtureFinishedLookup : (actor : Nat) -> (cell : PairFiber) ->
  lookupEntries @{pairNames} actor fixtureFinishedEntries = Just cell -> cell = fixtureFinishedRegistrar
fixtureFinishedLookup actor cell found with (decEq @{pairNames} actor 0)
  fixtureFinishedLookup 0 cell found | Yes Refl = sym (justInjective found)
  fixtureFinishedLookup actor cell found | No apart with (decEq @{pairNames} actor 4)
    fixtureFinishedLookup 4 cell found | No apart | Yes Refl = sym (justInjective found)
    fixtureFinishedLookup actor cell found | No apart | No other = void (nothingIsNotJust found)

0 fixtureClosedActive : {0 end : PairState} ->
  registryFibers {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String} (registry end) = fixtureFinishedEntries ->
  (actor : Nat) -> (row : L3R65ActiveRow pairNames end actor) ->
  componentProvisions (activeComponent row) = DGamma.CalculusChecks.toyEmptySpec
fixtureClosedActive {end} entries actor row@(MkL3R65ActiveRow component parent bit table undo view found) =
  cong (componentProvisions . fiberComponent) (fixtureFinishedLookup actor
    (MkFiber component parent bit table (Active undo view))
    (replace {p = \listed => lookupEntries @{pairNames} actor listed = Just (MkFiber component parent bit table (Active undo view))}
      entries (lookupByEntries (registry end) found)))
  where
    0 lookupByEntries : (rows : Registry Nat ToyKey ToyValue ToyRuntime String) ->
      lookupFiber @{pairNames} actor rows = Just (MkFiber component parent bit table (Active undo view)) ->
      lookupEntries @{pairNames} actor (bindings rows) = Just (MkFiber component parent bit table (Active undo view))
    lookupByEntries (MkCoeffectContext entries _) known = known

0 closedRegistrarProbe : (actor : Nat) -> (p : CoeffectSpec ToyKey) ->
  p = DGamma.CalculusChecks.toyEmptySpec -> (input : LocalState ToyKey ToyValue ToyRuntime p) ->
  (probe : PairGamma ** normalizeLocal @{pairKeys} p (fixtureDecodeUndo actor p probe) = normalizeLocal @{pairKeys} p input)
closedRegistrarProbe actor _ Refl (MkLocalState ambient table) = (fromWorld ambient **
  cong (\entries => MkLocalState ambient (restrictOwnedPreservingOrder @{pairKeys} DGamma.CalculusChecks.toyEmptySpec entries))
    (trans (noOwnedValues (localTable (fixtureDecodeUndo actor DGamma.CalculusChecks.toyEmptySpec (fromWorld ambient))))
      (sym (noOwnedValues table))))

export
0 pairExactUndoAgreement : {endL, endR : PairState} ->
  {left : Transitions (r213PairCut 0) endL} -> {right : Transitions (r213PairCut 0) endR} ->
  (rho : NameBijection Nat) -> ((n : Nat) -> renameForward rho n = n) ->
  (al : PairGuardAlphabet left) -> (ar : PairGuardAlphabet right) ->
  (tl : ExactPairTape left) -> (tr : ExactPairTape right) ->
  (ll : AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys left) ->
  (lr : AlignedTransitions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys right) ->
  ((actor : Nat) -> (row : L3R65ActiveRow pairNames endL actor) ->
    componentProvisions (activeComponent row) = DGamma.CalculusChecks.toyEmptySpec) ->
  ExactPairedUndo rho (fixturePhysicalRealization al tl ll) (fixturePhysicalRealization ar tr lr)
pairExactUndoAgreement rho names al ar tl tr ll lr emptyActive = MkExactPairedUndo
  (fixtureUndoReadback al tl ll) (fixtureUndoReadback ar tr lr)
  (\fl, fr, _, _, s, probe => trans (fixtureInverseIdle (fixturePhysicalRole al ll fl) s probe)
    (sym (fixtureInverseIdle (fixturePhysicalRole ar lr fr) s probe)))
  (\actor, p, g => cong (\owner => normalizeLocal @{pairKeys} p (fixtureDecodeUndo owner p g)) (sym (names actor)))
  (\actor, row, input => closedRegistrarProbe actor (componentProvisions (activeComponent row)) (emptyActive actor row) input)

export
0 compareExactControlsFixture :
  {endL, endR : PairState} -> (left : Transitions (r213PairCut 0) endL) -> (right : Transitions (r213PairCut 0) endR) ->
  (inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right) -> ExactSupportInputs r174ProvisionProtocol inputs ->
  PairGuardAlphabet left -> PairGuardAlphabet right -> ExactPairTape left -> ExactPairTape right ->
  ((n : Nat) -> renameForward (currentNameBijection (endpointRenaming inputs)) n = n) ->
  ((actor : Nat) -> (row : L3R65ActiveRow pairNames endL actor) ->
    componentProvisions (activeComponent row) = DGamma.CalculusChecks.toyEmptySpec) ->
  ReachedConfluenceResult inputs
compareExactControlsFixture left right inputs cap alphL alphR tapeL tapeR names emptyActive =
  theorem73ConfluenceOrderFreeExact left right inputs cap
    (fixturePhysicalRealization alphL tapeL (exactAlignedL cap))
    (fixturePhysicalRealization alphR tapeR (exactAlignedR cap))
    (fixturePhysicalObservation alphL tapeL (exactAlignedL cap))
    (fixturePhysicalObservation alphR tapeR (exactAlignedR cap))
    pairExactIteratorLaws pairExactIteratorLaws
    (\fl, fr, _, _, g => trans (fixtureForwardIdle (fixturePhysicalRole alphL (exactAlignedL cap) fl) g)
      (sym (fixtureForwardIdle (fixturePhysicalRole alphR (exactAlignedR cap) fr) g)))
    (pairExactUndoAgreement (currentNameBijection (endpointRenaming inputs)) names alphL alphR tapeL tapeR
      (exactAlignedL cap) (exactAlignedR cap) emptyActive)
    Refl (\g => MkL3R64MappedProjectedCut Refl (\n =>
      cong (\owner => bindings (effectTables (observePairGamma g) owner)) (sym (names n))))

export
0 pairABActiveDeclarations : (actor : Nat) -> (row : L3R65ActiveRow pairNames (r213PairCut 18) actor) ->
  componentProvisions (activeComponent row) = DGamma.CalculusChecks.toyEmptySpec
pairABActiveDeclarations = fixtureClosedActive fixtureFinishedAB

||| Both exact order-free Part (2) observations on the actual R214/R220
||| originals, using their independent complete iterator families and the
||| literal local probes of each retained registrar. This proof uses neither
||| TraceIndependent of Phase 1 nor an ambient-silence premise.
export
0 licensedPairExactConfluence : ReachedConfluenceResult pairInputs
licensedPairExactConfluence = case r220ReachedHealth of
  (wf, empty, _, quietAB, goodAB, _, quietBA, goodBA, totalAB, totalBA) =>
    case r220ReachedDiscipline of
      (alignBA, disciplineBA, _) => compareExactControlsFixture pairAB pairBA pairInputs
        (MkExactSupportInputs (licensedAlignment r213PairPlan) alignBA r213PairDiscipline disciplineBA wf empty
          quietAB quietBA goodAB goodBA totalAB totalBA pairUniqueAB pairUniqueBA pairControls)
        pairABAlphabet pairBAAlphabet pairExactAB pairExactBA pairEndpointNamesLiteral (fixtureClosedActive fixtureFinishedAB)
