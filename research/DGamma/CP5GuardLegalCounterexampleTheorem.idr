module DGamma.CP5GuardLegalCounterexampleTheorem

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalLeafProtocol
import DGamma.CP5ConfluencePaperCounterexample
import DGamma.CP5ConfluencePaperCounterexampleInputs
import DGamma.CP5ConfluencePaperCounterexampleNative
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5GuardLegalCounterexample
import DGamma.CP5GuardLegalIndependent
import DGamma.CP5L3R51OccursAfterAppend

import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5VestigialPruning
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

data ActivationTail : {0 first, end : CounterState} -> Transitions first end -> Type where
  EndTail : {0 state : CounterState} -> ActivationTail (NoTransitions {state})
  BeginNext : {0 first, middle, end : CounterState} -> (0 actor : Nat) ->
    {0 next : Transitions middle end} ->
    {0 checked : checkedApplyAction @{counterNameEq} @{counterKeyEq} (LBegin actor) first = Just (LBeginTag, middle)} ->
    ActivationTail next -> ActivationTail (MoreTransitions
      (Fired {before = first} {afterState = middle} counterNameEq counterKeyEq (LBegin actor) LBeginTag checked) next)
  FinishNext : {0 first, middle, end : CounterState} -> (0 actor : Nat) ->
    {0 next : Transitions middle end} ->
    {0 checked : checkedApplyAction @{counterNameEq} @{counterKeyEq} (LAdvance actor) first = Just (LFinishTag, middle)} ->
    ActivationTail next -> ActivationTail (MoreTransitions
      (Fired {before = first} {afterState = middle} counterNameEq counterKeyEq (LAdvance actor) LFinishTag checked) next)

public export
guardedProtocol : RegistrationProtocol Void NoValues Ambient Void
guardedProtocol = leafRegistrationProtocol (\_ => Nothing)

0 tailDiscipline : {0 first, end : CounterState} -> {0 tape : Transitions first end} ->
  ActivationTail tape -> RegistrationDiscipline guardedProtocol counterNameEq tape
tailDiscipline EndTail = RegistrationDisciplineEnd
tailDiscipline (BeginNext _ tail) = RegistrationDisciplineStep _ _ () (tailDiscipline tail)
tailDiscipline (FinishNext _ tail) = RegistrationDisciplineStep _ _ () (tailDiscipline tail)

data GuardedFront : {0 end : CounterState} -> Transitions emptyRegistryStart end -> Type where
  TwoRoots : {0 end : CounterState} -> {0 tail : Transitions insertedBoth end} ->
    {0 insertA : checkedApplyAction @{counterNameEq} @{counterKeyEq} (OInsert 0 Root rootA) emptyRegistryStart = Just (OInsertTag, insertedA)} ->
    {0 insertB : checkedApplyAction @{counterNameEq} @{counterKeyEq} (OInsert 1 Root rootB) insertedA = Just (OInsertTag, insertedBoth)} ->
    ActivationTail tail -> GuardedFront (MoreTransitions
      (Fired {before = emptyRegistryStart} {afterState = insertedA} counterNameEq counterKeyEq (OInsert 0 Root rootA) OInsertTag insertA)
      (MoreTransitions (Fired {before = insertedA} {afterState = insertedBoth} counterNameEq counterKeyEq
        (OInsert 1 Root rootB) OInsertTag insertB) tail))

0 frontAB : GuardedFront guardedAB
frontAB = TwoRoots (BeginNext 0 (FinishNext 0 (BeginNext 1 (FinishNext 1 EndTail))))

0 frontBA : GuardedFront guardedBA
frontBA = TwoRoots (BeginNext 1 (FinishNext 1 (BeginNext 0 (FinishNext 0 EndTail))))

0 noRootBegin : {0 first, middle : CounterState} -> {0 actor : Nat} ->
  {0 checked : checkedApplyAction @{counterNameEq} @{counterKeyEq} (LBegin actor) first = Just (LBeginTag, middle)} ->
  RootOrchestrationStep counterNameEq (Fired {before = first} {afterState = middle} counterNameEq counterKeyEq
    (LBegin actor) LBeginTag checked) -> Void
noRootBegin (RootInsertStep Refl) impossible
noRootBegin (RootRetireStep _ _ _ Refl) impossible
noRootBegin (RootRemoveStep _ _ _ Refl) impossible

0 noRootFinish : {0 first, middle : CounterState} -> {0 actor : Nat} ->
  {0 checked : checkedApplyAction @{counterNameEq} @{counterKeyEq} (LAdvance actor) first = Just (LFinishTag, middle)} ->
  RootOrchestrationStep counterNameEq (Fired {before = first} {afterState = middle} counterNameEq counterKeyEq
    (LAdvance actor) LFinishTag checked) -> Void
noRootFinish (RootInsertStep Refl) impossible
noRootFinish (RootRetireStep _ _ _ Refl) impossible
noRootFinish (RootRemoveStep _ _ _ Refl) impossible

0 externalTails : {0 li, lf, ri, rf : CounterState} ->
  {0 left : Transitions li lf} -> {0 right : Transitions ri rf} ->
  ActivationTail left -> ActivationTail right -> SameExternalOrchestration counterNameEq left right
externalTails (BeginNext _ tail) right = SkipLeftInternal _ _ noRootBegin (externalTails tail right)
externalTails (FinishNext _ tail) right = SkipLeftInternal _ _ noRootFinish (externalTails tail right)
externalTails EndTail (BeginNext _ tail) = SkipRightInternal _ _ noRootBegin (externalTails EndTail tail)
externalTails EndTail (FinishNext _ tail) = SkipRightInternal _ _ noRootFinish (externalTails EndTail tail)
externalTails EndTail EndTail = SameExternalOrchestrationEnd

0 externalFronts : {0 lf, rf : CounterState} ->
  {0 left : Transitions emptyRegistryStart lf} -> {0 right : Transitions emptyRegistryStart rf} ->
  GuardedFront left -> GuardedFront right -> SameExternalOrchestration counterNameEq left right
externalFronts (TwoRoots lt) (TwoRoots rt) =
  MatchExternalInput (OInsert 0 Root rootA) _ _ (RootInsertStep Refl) _ _ (RootInsertStep Refl) Refl Refl
    (MatchExternalInput (OInsert 1 Root rootB) _ _ (RootInsertStep Refl) _ _ (RootInsertStep Refl) Refl Refl
      (externalTails lt rt))

0 rootBirthTails : {0 li, lf, ri, rf : CounterState} ->
  {0 left : Transitions li lf} -> {0 right : Transitions ri rf} ->
  (lo, ro : Nat) -> ActivationTail left -> ActivationTail right ->
  ExternalRootBirthCorrespondence identityRegistrationGenerationBijection lo left ro right
rootBirthTails lo ro (BeginNext actor tail) right =
  SkipLeftNonExternalRootBirth (LBegin actor) _ _ Refl Refl (rootBirthTails (S lo) ro tail right)
rootBirthTails lo ro (FinishNext actor tail) right =
  SkipLeftNonExternalRootBirth (LAdvance actor) _ _ Refl Refl (rootBirthTails (S lo) ro tail right)
rootBirthTails lo ro EndTail (BeginNext actor tail) =
  SkipRightNonExternalRootBirth (LBegin actor) _ _ Refl Refl (rootBirthTails lo (S ro) EndTail tail)
rootBirthTails lo ro EndTail (FinishNext actor tail) =
  SkipRightNonExternalRootBirth (LAdvance actor) _ _ Refl Refl (rootBirthTails lo (S ro) EndTail tail)
rootBirthTails lo ro EndTail EndTail = ExternalRootBirthCorrespondenceEnd

0 rootBirthFronts : {0 lf, rf : CounterState} ->
  {0 left : Transitions emptyRegistryStart lf} -> {0 right : Transitions emptyRegistryStart rf} ->
  GuardedFront left -> GuardedFront right ->
  ExternalRootBirthCorrespondence identityRegistrationGenerationBijection 0 left 0 right
rootBirthFronts (TwoRoots lt) (TwoRoots rt) = MatchExternalRootBirth _ _ _ _ Refl Refl Refl
  (MatchExternalRootBirth _ _ _ _ Refl Refl Refl (rootBirthTails 2 2 lt rt))

0 treeFromTails : {0 li, lf, ri, rf : CounterState} ->
  {0 left : Transitions li lf} -> {0 right : Transitions ri rf} ->
  (lo, ro : Nat) -> (ls, rs : RegistrationIndexState Nat) ->
  ActivationTail left -> ActivationTail right ->
  RegistrationTraceCorrespondence counterNameEq identityRegistrationGenerationBijection
    lo ls left (scanInput lo ls left) ro rs right (scanInput ro rs right) [] []
treeFromTails lo ro ls rs (BeginNext actor tail) right =
  SkipLeftNonRegistration (LBegin actor) _ _ Refl Refl
    (treeFromTails (S lo) ro (advanceRegistrationIndex @{counterNameEq} lo (the CounterAction (LBegin actor)) ls) rs tail right)
treeFromTails lo ro ls rs (FinishNext actor tail) right =
  SkipLeftNonRegistration (LAdvance actor) _ _ Refl Refl
    (treeFromTails (S lo) ro (advanceRegistrationIndex @{counterNameEq} lo (the CounterAction (LAdvance actor)) ls) rs tail right)
treeFromTails lo ro ls rs EndTail (BeginNext actor tail) =
  SkipRightNonRegistration (LBegin actor) _ _ Refl Refl
    (treeFromTails lo (S ro) ls (advanceRegistrationIndex @{counterNameEq} ro (the CounterAction (LBegin actor)) rs) EndTail tail)
treeFromTails lo ro ls rs EndTail (FinishNext actor tail) =
  SkipRightNonRegistration (LAdvance actor) _ _ Refl Refl
    (treeFromTails lo (S ro) ls (advanceRegistrationIndex @{counterNameEq} ro (the CounterAction (LAdvance actor)) rs) EndTail tail)
treeFromTails lo ro ls rs EndTail EndTail = RegistrationCorrespondenceEnd

0 treeFromFronts : {0 lf, rf : CounterState} ->
  {0 left : Transitions emptyRegistryStart lf} -> {0 right : Transitions emptyRegistryStart rf} ->
  GuardedFront left -> GuardedFront right -> RegistrationTraceCorrespondence counterNameEq
    identityRegistrationGenerationBijection
    0 DGamma.CP3.emptyRegistrationIndex left (scanInput 0 DGamma.CP3.emptyRegistrationIndex left)
    0 DGamma.CP3.emptyRegistrationIndex right (scanInput 0 DGamma.CP3.emptyRegistrationIndex right) [] []
treeFromFronts (TwoRoots left) (TwoRoots right) =
  SkipLeftNonRegistration (OInsert 0 Root rootA) _ _ Refl Refl
    (SkipLeftNonRegistration (OInsert 1 Root rootB) _ _ Refl Refl
      (SkipRightNonRegistration (OInsert 0 Root rootA) _ _ Refl Refl
        (SkipRightNonRegistration (OInsert 1 Root rootB) _ _ Refl Refl (treeFromTails 2 2 _ _ left right))))

0 guardedTree : RegistrationCorrespondenceByGeneration counterNameEq
  identityRegistrationGenerationBijection guardedAB guardedBA
guardedTree = MkRegistrationCorrespondenceByGeneration
  (scanInput 0 DGamma.CP3.emptyRegistrationIndex guardedAB)
  (scanInput 0 DGamma.CP3.emptyRegistrationIndex guardedBA) (treeFromFronts frontAB frontBA)

public export
0 guardedInputs : SameOrchestrationModuloGenerated counterNameEq counterKeyEq guardedAB guardedBA
guardedInputs = MkSameOrchestrationModuloGenerated identityRegistrationGenerationBijection
  (externalFronts frontAB frontBA) (rootBirthFronts frontAB frontBA) guardedTree
  (MkCurrentEndpointRenaming identityNameBijection (\_, _, _, _ => Refl) (\_, _, _, _ => Refl)
    (\actor, generation, found => Right (generation ** (Refl, found)))
    (\actor, generation, found => Right (generation ** (Refl, found))))

0 noTailBirth : {0 first, end : CounterState} -> {0 tape : Transitions first end} ->
  ActivationTail tape -> (i : Nat) -> rawInsertionNameAt Nat Void Ambient Void NoValues i tape = Nothing
noTailBirth EndTail i = Refl
noTailBirth (BeginNext _ tail) Z = Refl
noTailBirth (FinishNext _ tail) Z = Refl
noTailBirth (BeginNext _ tail) (S i) = noTailBirth tail i
noTailBirth (FinishNext _ tail) (S i) = noTailBirth tail i

birthAtFront : Nat -> Maybe Nat
birthAtFront Z = Just 0
birthAtFront (S Z) = Just 1
birthAtFront (S (S i)) = Nothing

0 frontBirths : {0 end : CounterState} -> {0 tape : Transitions emptyRegistryStart end} ->
  GuardedFront tape -> (i : Nat) -> rawInsertionNameAt Nat Void Ambient Void NoValues i tape = birthAtFront i
frontBirths (TwoRoots _) Z = Refl
frontBirths (TwoRoots _) (S Z) = Refl
frontBirths (TwoRoots tail) (S (S i)) = noTailBirth tail i

0 sameBirth : (i, j, actor : Nat) -> birthAtFront i = Just actor -> birthAtFront j = Just actor -> i = j
sameBirth 0 0 _ _ _ = Refl
sameBirth 0 1 actor l r = case trans l (sym r) of Refl impossible
sameBirth 1 0 actor l r = case trans l (sym r) of Refl impossible
sameBirth 1 1 _ _ _ = Refl
sameBirth (S (S i)) _ _ Refl _ impossible
sameBirth _ (S (S j)) _ _ Refl impossible

0 frontUnique : {0 end : CounterState} -> {0 tape : Transitions emptyRegistryStart end} ->
  GuardedFront tape -> UniqueRawNameInsertions Nat Void Ambient Void NoValues counterNameEq counterKeyEq tape
frontUnique {tape} front = MkUniqueRawNameInsertions $ \actor, lp, rp, lc, rc, left, right =>
  sameBirth (locatedActionOrdinal left) (locatedActionOrdinal right) actor
    (trans (sym (frontBirths front (locatedActionOrdinal left)))
      (rawInsertionNameAtLocated Nat Void Ambient Void NoValues tape actor lp lc left))
    (trans (sym (frontBirths front (locatedActionOrdinal right)))
      (rawInsertionNameAtLocated Nat Void Ambient Void NoValues tape actor rp rc right))

controlAction : CounterAction -> Bool
controlAction (ORetire _) = True
controlAction (ORemove _) = True
controlAction _ = False

0 tailNotControl : {0 first, end, s, t : CounterState} ->
  {0 trace : Transitions first end} -> {0 step : Transition s t} ->
  ActivationTail trace -> OccursIn step trace -> controlAction (transitionAction step) = False
tailNotControl (BeginNext _ _) OccursHere = Refl
tailNotControl (FinishNext _ _) OccursHere = Refl
tailNotControl (BeginNext _ tail) (OccursLater later) = tailNotControl tail later
tailNotControl (FinishNext _ tail) (OccursLater later) = tailNotControl tail later

0 consNotControl : {0 first, middle, end, s, t : CounterState} ->
  {0 head : Transition first middle} -> {0 tail : Transitions middle end} -> {0 step : Transition s t} ->
  controlAction (transitionAction head) = False ->
  (OccursIn step tail -> controlAction (transitionAction step) = False) ->
  OccursIn step (MoreTransitions head tail) -> controlAction (transitionAction step) = False
consNotControl first later OccursHere = first
consNotControl first later (OccursLater inside) = later inside

0 frontNotControl : {0 end, s, t : CounterState} ->
  {0 trace : Transitions emptyRegistryStart end} -> {0 step : Transition s t} ->
  GuardedFront trace -> OccursIn step trace -> controlAction (transitionAction step) = False
frontNotControl (TwoRoots tail) = consNotControl Refl (consNotControl Refl (tailNotControl tail))

0 exactOcc : {0 end : CounterState} -> {0 trace : Transitions emptyRegistryStart end} ->
  {0 action : CounterAction} -> (occ : LocatedActionOccurrence action trace) -> OccursIn (locatedTransition occ) trace
exactOcc occ = replace {p = OccursIn (locatedTransition occ)} (actionOccurrenceDecomposition occ)
  (l3r51OccursAfterAppend (beforeActionOccurrence occ)
    (MoreTransitions (locatedTransition occ) (afterActionOccurrence occ)) OccursHere)

0 noControl : {0 end : CounterState} -> {0 trace : Transitions emptyRegistryStart end} ->
  GuardedFront trace -> LocatedGeneratedOrchestration Nat Void Ambient Void NoValues counterNameEq trace -> Void
noControl front occurrence =
  case trans (sym (cong controlAction (locatedAction (generatedOccurrence occurrence))))
    (frontNotControl front (exactOcc (generatedOccurrence occurrence))) of
    bad => reject (generatedRemoval occurrence) (generatedActor occurrence) bad
  where
    0 reject : (remove : Bool) -> (actor : Nat) ->
      controlAction (generatedOrchestrationAction Nat Void Ambient Void NoValues remove actor) = False -> Void
    reject False actor bad = absurd bad
    reject True actor bad = absurd bad

public export
0 guardedGeneratedPaired : GeneratedOrchestrationPaired Nat Void Ambient Void NoValues counterNameEq
  guardedAB guardedBA (generatedGenerationBijection guardedInputs)
guardedGeneratedPaired = MkGeneratedOrchestrationPaired
  (\control => void (noControl frontAB control)) (\control => void (noControl frontBA control))
  (\control => void (noControl frontAB control)) (\control => void (noControl frontAB control))
  (\control => void (noControl frontBA control)) (\control => void (noControl frontBA control))
  (\control => void (noControl frontAB control)) (\control => void (noControl frontBA control))

0 alignedTail : {0 first, end : CounterState} -> {0 tape : Transitions first end} ->
  ActivationTail tape -> AlignedTransitions Nat Void Ambient Void NoValues counterNameEq counterKeyEq tape
alignedTail EndTail = AlignedEnd
alignedTail (BeginNext _ tail) = AlignedStep _ _ _ _ (alignedTail tail)
alignedTail (FinishNext _ tail) = AlignedStep _ _ _ _ (alignedTail tail)

public export
record GuardedNativePremises (end : CounterState) (trace : Transitions emptyRegistryStart end) where
  constructor MkGuardedNativePremises
  0 guardAligned : AlignedTransitions Nat Void Ambient Void NoValues counterNameEq counterKeyEq trace
  0 guardDiscipline : RegistrationDiscipline guardedProtocol counterNameEq trace
  0 guardEmpty : bindings (registry emptyRegistryStart) = []
  0 guardValid : registryWellFormed @{counterNameEq} @{counterKeyEq} emptyRegistryStart = True
  0 guardQuiet : quiet @{counterNameEq} @{counterKeyEq} end = True
  0 guardClean : noFailedFibers end = True
  0 guardTotal : TraceComponentsTotal counterNameEq counterKeyEq trace
  0 guardFresh : UniqueRawNameInsertions Nat Void Ambient Void NoValues counterNameEq counterKeyEq trace
  0 guardIndependent : GuardLegalIndependent counterNameEq counterKeyEq trace

0 premisesFor : {0 end : CounterState} -> (0 trace : Transitions emptyRegistryStart end) ->
  GuardedFront trace -> quiet @{counterNameEq} @{counterKeyEq} end = True -> noFailedFibers end = True ->
  GuardLegalIndependent counterNameEq counterKeyEq trace -> GuardedNativePremises end trace
premisesFor _ front@(TwoRoots tail) quietEnd clean independent = MkGuardedNativePremises
  (AlignedStep _ _ _ _ (AlignedStep _ _ _ _ (alignedTail tail)))
  (RegistrationDisciplineStep _ _ (1 ** Refl) (RegistrationDisciplineStep _ _ (1 ** Refl) (tailDiscipline tail)))
  Refl Refl quietEnd clean (counterProvisionsTotal _) (frontUnique front) independent

public export
0 guardedPremisesAB : GuardedNativePremises endpointAB guardedAB
guardedPremisesAB = premisesFor guardedAB frontAB (fst guardedABHealth) (snd guardedABHealth) guardedABIndependent

public export
0 guardedPremisesBA : GuardedNativePremises endpointBA guardedBA
guardedPremisesBA = premisesFor guardedBA frontBA (fst guardedBAHealth) (snd guardedBAHealth) guardedBAIndependent

public export
FixturePruning : List Nat -> Registry Nat Void NoValues Ambient Void -> Registry Nat Void NoValues Ambient Void -> Type
FixturePruning = VestigialPruning {name = Nat} {key = Void} {world = Ambient} {error = Void} {value = NoValues} counterNameEq

0 noPruningChange : {0 source, target : Registry Nat Void NoValues Ambient Void} ->
  {0 withdrawn : List Nat} ->
  ((actor : Nat) -> Not (map retired (lookupFiber {key = Void} {value = NoValues} {world = Ambient} {error = Void}
    @{counterNameEq} actor source) = Just True)) -> FixturePruning withdrawn source target -> target = source
noPruningChange notRetired PruneDone = Refl
noPruningChange notRetired (PruneLeaf actor _ _ _ _ found _ _ _) =
  void (notRetired actor (cong (map retired) found))

0 stateEta : (state : CounterState) -> MkSystemState (worldState state) (registry state) = state
stateEta (MkSystemState _ _) = Refl

0 guardedPruningABLiteral : {0 target : Registry Nat Void NoValues Ambient Void} -> {0 withdrawn : List Nat} ->
  FixturePruning withdrawn (registry endpointAB) target ->
  MkSystemState (worldState endpointAB) target = endpointAB
guardedPruningABLiteral prune = trans (cong (MkSystemState (worldState endpointAB)) (noPruningChange noGuardedRetiredAB prune))
  (stateEta endpointAB)

0 guardedPruningBALiteral : {0 target : Registry Nat Void NoValues Ambient Void} -> {0 withdrawn : List Nat} ->
  FixturePruning withdrawn (registry endpointBA) target ->
  MkSystemState (worldState endpointBA) target = endpointBA
guardedPruningBALiteral prune = trans (cong (MkSystemState (worldState endpointBA)) (noPruningChange noGuardedRetiredBA prune))
  (stateEta endpointBA)

||| The complete guard-local premise instance is guardedPremisesAB/BA,
||| guardedInputs, and guardedGeneratedPaired. The repaired Part (2)
||| conclusion fails even if the withdrawal lists and name map can be chosen.
public export
0 guardLegalPart2Refuted : (chi : NameBijection Nat) ->
  {0 targetL, targetR : Registry Nat Void NoValues Ambient Void} -> {0 withdrawnL, withdrawnR : List Nat} ->
  FixturePruning withdrawnL (registry endpointAB) targetL ->
  FixturePruning withdrawnR (registry endpointBA) targetR ->
  SystemEquivalentByRenaming Nat Void Ambient Void NoValues counterNameEq counterKeyEq chi
    (MkSystemState (worldState endpointAB) targetL) (MkSystemState (worldState endpointBA) targetR) -> Void
guardLegalPart2Refuted chi {targetR} pruneL pruneR related = guardedEndpointsNotRelated chi
  (replace {p = \right => SystemEquivalentByRenaming Nat Void Ambient Void NoValues counterNameEq counterKeyEq
    chi endpointAB right} (guardedPruningBALiteral pruneR)
    (replace {p = \left => SystemEquivalentByRenaming Nat Void Ambient Void NoValues counterNameEq counterKeyEq
      chi left (MkSystemState (worldState endpointBA) targetR)} (guardedPruningABLiteral pruneL) related))

0 noCommonGuardedEndpoint : {0 chosen : CounterState} -> (leftMap, rightMap : NameBijection Nat) ->
  SystemEquivalentByRenaming Nat Void Ambient Void NoValues counterNameEq counterKeyEq leftMap endpointAB chosen ->
  SystemEquivalentByRenaming Nat Void Ambient Void NoValues counterNameEq counterKeyEq rightMap endpointBA chosen -> Void
noCommonGuardedEndpoint {chosen} leftMap rightMap preservesL preservesR =
  noActiveCounterObservation (renameBackward rightMap (renameForward leftMap 0)) $ \probe =>
    trans (observeRelatedUndo probe (renamedControls preservesL 0))
      (trans (sym (cong (\owner => activeUndoWorld probe (lookupCounter chosen owner))
        (renameRightInverse rightMap (renameForward leftMap 0))))
        (sym (observeRelatedUndo probe (renamedControls preservesR (renameBackward rightMap (renameForward leftMap 0))))))

||| Part (1) cannot produce even an arbitrary shared endpoint admitting the
||| two required control observations, let alone its least checked word.
public export
0 guardLegalPart1Refuted : {0 chosen : CounterState} -> (leftMap, rightMap : NameBijection Nat) ->
  {0 targetL, targetR : Registry Nat Void NoValues Ambient Void} -> {0 withdrawnL, withdrawnR : List Nat} ->
  FixturePruning withdrawnL (registry endpointAB) targetL -> FixturePruning withdrawnR (registry endpointBA) targetR ->
  SystemEquivalentByRenaming Nat Void Ambient Void NoValues counterNameEq counterKeyEq leftMap
    (MkSystemState (worldState endpointAB) targetL) chosen ->
  SystemEquivalentByRenaming Nat Void Ambient Void NoValues counterNameEq counterKeyEq rightMap
    (MkSystemState (worldState endpointBA) targetR) chosen -> Void
guardLegalPart1Refuted {chosen} leftMap rightMap pruneL pruneR preservesL preservesR =
  noCommonGuardedEndpoint leftMap rightMap
    (replace {p = \left => SystemEquivalentByRenaming Nat Void Ambient Void NoValues counterNameEq counterKeyEq
      leftMap left chosen} (guardedPruningABLiteral pruneL) preservesL)
    (replace {p = \right => SystemEquivalentByRenaming Nat Void Ambient Void NoValues counterNameEq counterKeyEq
      rightMap right chosen} (guardedPruningBALiteral pruneR) preservesR)
