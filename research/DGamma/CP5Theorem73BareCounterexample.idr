module DGamma.CP5Theorem73BareCounterexample

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5CanonicalLeafProtocol
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5Theorem73BareInputs
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7NoKeyEffectsEqual
import DGamma.CP5L3R7NoKeyStableObserved
import DGamma.CP5L3R7NoKeyTransformationsTotal
import DGamma.CP5L3R14OutputsCommute
import DGamma.CP5L3R14OutputCertificate
import DGamma.CP5UniqueRawNameInsertions
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

private
0 names : DecEq Nat
names = %search

private
0 keys : DecEq Void
keys = %search

private
Cut : Type
Cut = SystemState Nat Void (const Unit) Unit Void

private
Label : Type
Label = Action Nat Void (const Unit) Unit Void

private
leaf : Component Void (const Unit) Unit Void
leaf = MkComponent emptySpec emptySpec []

private
stage : StepEffect Void (const Unit) Unit Void [] emptySpec
stage = MkStepEffect (Just 0) (\_, s => Right (s, id)) recover
  where
    0 recover : {auto keyEq : DecEq Void} -> (inputs : DepValues Void (const Unit) []) ->
      (before, after : LocalState Void (const Unit) Unit emptySpec) ->
      (undo : LocalState Void (const Unit) Unit emptySpec -> LocalState Void (const Unit) Unit emptySpec) ->
      Right (before, id) = Right (after, undo) -> normalizeLocal emptySpec before = before ->
      undo (normalizeLocal emptySpec after) = before
    recover NoDepValues before _ _ Refl canonical = canonical

private
registrar : Component Void (const Unit) Unit Void
registrar = MkComponent emptySpec emptySpec [stage]

private
protocol : RegistrationProtocol Void (const Unit) Unit Void
protocol = leafRegistrationProtocol catalog
  where
    catalog : Nat -> Maybe (c : Component Void (const Unit) Unit Void **
      (dependencies (componentDependencies c) = [], untaggedProgram (componentProgram c) = True))
    catalog Z = Just (leaf ** (Refl, Refl))
    catalog (S _) = Nothing

private
origin : Cut
origin = MkSystemState () emptyContext

private
0 next : Cut -> Label -> Cut
next s a = maybe s snd (checkedApplyAction @{names} @{keys} a s)

private
0 inserted : Cut
inserted = next origin (OInsert 0 Root registrar)

private
0 reloading : Cut
reloading = next inserted (LBegin 0)

private
0 registered : Cut
registered = next reloading (OInsert 1 (ChildOf 0) leaf)

private
0 leftEnd : Cut
leftEnd = next reloading (LAdvance 0)

private
0 beforeRetire : Cut
beforeRetire = next registered (LAdvance 0)

private
0 rightEnd : Cut
rightEnd = next beforeRetire (ORetire 1)

private
0 insert : Transition origin inserted
insert = Fired names keys (OInsert 0 Root registrar) OInsertTag Refl

private
0 begin : Transition inserted reloading
begin = Fired names keys (LBegin 0) LBeginTag Refl

private
0 child : Transition reloading registered
child = Fired names keys (OInsert 1 (ChildOf 0) leaf) OInsertTag Refl

private
0 leftFinish : Transition reloading leftEnd
leftFinish = Fired names keys (LAdvance 0) LFinishTag Refl

private
0 rightFinish : Transition registered beforeRetire
rightFinish = Fired names keys (LAdvance 0) LFinishTag Refl

private
0 retire : Transition beforeRetire rightEnd
retire = Fired names keys (ORetire 1) ORetireTag Refl

private
0 left : Transitions origin leftEnd
left = MoreTransitions insert (MoreTransitions begin (MoreTransitions leftFinish NoTransitions))

private
0 rightAfterChild : Transitions registered rightEnd
rightAfterChild = MoreTransitions rightFinish (MoreTransitions retire NoTransitions)

private
0 right : Transitions origin rightEnd
right = MoreTransitions insert (MoreTransitions begin (MoreTransitions child rightAfterChild))

private
0 lifecycleInternal : {0 before, after : Cut} -> (0 edge : Transition before after) ->
  isLifecycleAction (transitionAction edge) = True -> RootOrchestrationStep names edge -> Void
lifecycleInternal edge life (RootInsertStep shape) with (trans (sym life) (cong isLifecycleAction shape))
  _ | Refl impossible
lifecycleInternal edge life (RootRetireStep _ _ _ shape) with (trans (sym life) (cong isLifecycleAction shape))
  _ | Refl impossible
lifecycleInternal edge life (RootRemoveStep _ _ _ shape) with (trans (sym life) (cong isLifecycleAction shape))
  _ | Refl impossible

private
0 childInternal : RootOrchestrationStep names child -> Void
childInternal (RootInsertStep Refl) impossible
childInternal (RootRetireStep _ _ _ Refl) impossible
childInternal (RootRemoveStep _ _ _ Refl) impossible

private
0 retireInternal : RootOrchestrationStep names retire -> Void
retireInternal (RootInsertStep Refl) impossible
retireInternal (RootRemoveStep _ _ _ Refl) impossible
retireInternal (RootRetireStep {n} fiber found root shape) =
  case sym (cong actionOwner shape) of
    atOne => case trans (cong fiberParent (justInjective (replace
      {p = \actor => lookupFiber @{names} actor (registry beforeRetire) = Just fiber}
      atOne found))) root of
        Refl impossible

private
0 sameRoots : SameExternalOrchestration names left right
sameRoots = MatchExternalInput (OInsert 0 Root registrar) insert _ (RootInsertStep Refl)
  insert _ (RootInsertStep Refl) Refl Refl
  (SkipLeftInternal begin _ (lifecycleInternal begin Refl)
    (SkipLeftInternal leftFinish _ (lifecycleInternal leftFinish Refl)
      (SkipRightInternal begin _ (lifecycleInternal begin Refl)
        (SkipRightInternal child _ childInternal
          (SkipRightInternal rightFinish _ (lifecycleInternal rightFinish Refl)
            (SkipRightInternal retire _ retireInternal SameExternalOrchestrationEnd))))))

private
0 noKeyIndependent : {0 first, end : Cut} -> {tape : Transitions first end} ->
  TraceIndependent Nat Void Unit Void (const Unit) keys tape
noKeyIndependent {tape} = MkTraceIndependent
  (\_, _, _, a, b => l3r14OutputsCommute keys (runTraceEffectTransformation a)
    (runTraceEffectTransformation b) (observations a) (observations b))
  (\_, _, _, stageAt, other, start => case l3r7NoKeyTransformationsTotal other start of
    (moved ** ran) => l3r7NoKeyStableObserved keys stageAt
      (runTraceEffectTransformation other) start (Just moved) ran)
  where
    0 observations : {actor : Nat} ->
      (t : TraceEffectTransformation Nat Void Unit Void (const Unit) actor tape) ->
      L3R14OutputCertificate keys (runTraceEffectTransformation t)
    observations transform start = case l3r7NoKeyTransformationsTotal transform start of
      (output ** ran) => (output ** (ran, l3r7NoKeyEffectsEqual keys output start))

private
0 noRecoveryFinish : ParentRecoveryStep 0 rightFinish -> Void
noRecoveryFinish (ParentLeaves Refl) impossible
noRecoveryFinish (ParentDivertsBefore Refl) impossible
noRecoveryFinish (ParentDivertsAfter _ Refl) impossible
noRecoveryFinish (ParentRaises _ Refl) impossible

private
0 noRecoveryRetire : ParentRecoveryStep 0 retire -> Void
noRecoveryRetire (ParentLeaves Refl) impossible
noRecoveryRetire (ParentDivertsBefore Refl) impossible
noRecoveryRetire (ParentDivertsAfter Refl _) impossible
noRecoveryRetire (ParentRaises Refl _) impossible

private
0 childYield : ParentRegistrationYield protocol names 0 leaf reloading
childYield = MkParentRegistrationYield _ Refl stage [] id EmptyView Refl Here 0 1 Refl Refl 0 Refl Refl

||| The original counterexample isolates the missing Def. 47 obligation.
export
0 rightRegistrationsTaken : RegistrationsTaken protocol names right
rightRegistrationsTaken = Refl

export
0 leftRegistrationsNotTaken : Not (RegistrationsTaken protocol names left)
leftRegistrationsNotTaken Refl impossible

private
0 rightDisc : RegistrationDiscipline protocol names right
rightDisc = RegistrationDisciplineStep insert _ (0 ** Refl)
  (RegistrationDisciplineStep begin _ ()
    (RegistrationDisciplineStep child _ (childYield, ParentDoesNotRecover
      (NoParentRecoveryStep rightFinish _ noRecoveryFinish
        (NoParentRecoveryStep retire _ noRecoveryRetire NoParentRecoveryEnd)))
      (RegistrationDisciplineStep rightFinish _ ()
        (RegistrationDisciplineStep retire _ () RegistrationDisciplineEnd))))

private
0 leftDisc : RegistrationDiscipline protocol names left
leftDisc = RegistrationDisciplineStep insert _ (0 ** Refl)
  (RegistrationDisciplineStep begin _ ()
    (RegistrationDisciplineStep leftFinish _ () RegistrationDisciplineEnd))

private
insertionSite : Nat -> Nat
insertionSite Z = Z
insertionSite (S _) = 2

private
0 leftSite : (site, actor : Nat) ->
  rawInsertionNameAt Nat Void Unit Void (const Unit) site left = Just actor -> site = insertionSite actor
leftSite Z _ found = rewrite sym (justInjective found) in Refl
leftSite (S Z) _ Refl impossible
leftSite (S (S Z)) _ Refl impossible
leftSite (S (S (S _))) _ Refl impossible

private
0 rightSite : (site, actor : Nat) ->
  rawInsertionNameAt Nat Void Unit Void (const Unit) site right = Just actor -> site = insertionSite actor
rightSite Z _ found = rewrite sym (justInjective found) in Refl
rightSite (S Z) _ Refl impossible
rightSite (S (S Z)) _ found = rewrite sym (justInjective found) in Refl
rightSite (S (S (S Z))) _ Refl impossible
rightSite (S (S (S (S Z)))) _ Refl impossible
rightSite (S (S (S (S (S _))))) _ Refl impossible

private
0 rawUnique : {0 end : Cut} -> (0 tape : Transitions origin end) ->
  ((site, actor : Nat) -> rawInsertionNameAt Nat Void Unit Void (const Unit) site tape = Just actor ->
    site = insertionSite actor) ->
  UniqueRawNameInsertions Nat Void Unit Void (const Unit) names keys tape
rawUnique tape identify = MkUniqueRawNameInsertions (\actor, p, q, c, d, x, y =>
  trans (identify _ actor (rawInsertionNameAtLocated Nat Void Unit Void (const Unit) tape actor p c x))
    (sym (identify _ actor (rawInsertionNameAtLocated Nat Void Unit Void (const Unit) tape actor q d y))))

private
0 NoChildBirth : {0 first, end : Cut} -> (0 tape : Transitions first end) -> Type
NoChildBirth tape = (child, parent : Nat) -> (c : Component Void (const Unit) Unit Void) ->
  ActionOccurs (OInsert child (ChildOf parent) c) tape -> Void

private
0 noBirthOnLeft : NoChildBirth left
noBirthOnLeft _ _ _ (ActionOccursHere _ _ Refl) impossible
noBirthOnLeft _ _ _ (ActionOccursLater _ _ (ActionOccursHere _ _ Refl)) impossible
noBirthOnLeft _ _ _ (ActionOccursLater _ _ (ActionOccursLater _ _ (ActionOccursHere _ _ Refl))) impossible

private
0 rightNoUnload : (actor : Nat) -> NoParentUnload actor right
rightNoUnload actor = NoParentUnloadStep insert _ (\case Refl impossible)
  (NoParentUnloadStep begin _ (\case Refl impossible)
    (NoParentUnloadStep child _ (\case Refl impossible)
      (NoParentUnloadStep rightFinish _ (\case Refl impossible)
        (NoParentUnloadStep retire _ (\case Refl impossible) NoParentUnloadEnd))))

private
0 unloadCannotOccur : {0 first, end : Cut} -> {0 tape : Transitions first end} -> {0 actor : Nat} ->
  NoParentUnload actor tape -> ActionOccurs (LUnload actor) tape -> Void
unloadCannotOccur (NoParentUnloadStep _ _ rejects _) (ActionOccursHere _ _ exact) = rejects exact
unloadCannotOccur (NoParentUnloadStep _ _ _ tail) (ActionOccursLater _ _ seen) = unloadCannotOccur tail seen

private
0 noUnloadTail : {0 first, middle, end : Cut} -> {0 edge : Transition first middle} ->
  {0 tape : Transitions middle end} -> {0 actor : Nat} ->
  NoParentUnload actor (MoreTransitions edge tape) -> NoParentUnload actor tape
noUnloadTail (NoParentUnloadStep _ _ _ tail) = tail

private
0 pendingNotEmpty : {0 a : Type} -> (prior : List a) -> {0 event : a} -> {0 tail : List a} ->
  prior ++ (event :: tail) = [] -> Void
pendingNotEmpty [] Refl impossible
pendingNotEmpty (_ :: _) Refl impossible

||| A complete scanner cannot discard a right birth without an unload, or
||| consume one without a left birth. Queuing one just postpones the failure.
private
0 noRightBirths :
  {0 firstL, finalL, firstR, finalR : Cut} ->
  {0 l : Transitions firstL finalL} -> {0 r : Transitions firstR finalR} ->
  {0 ol, or : Nat} -> {0 il, fl, ir, fr : RegistrationIndexState Nat} ->
  {0 rho : RegistrationGenerationBijection Nat} ->
  {0 pl, pr : List (RegistrationEvent Nat Void Unit Void (const Unit))} ->
  RegistrationTraceCorrespondence names rho ol il l fl or ir r fr pl pr ->
  pl = [] -> NoChildBirth l -> ((actor : Nat) -> NoParentUnload actor r) ->
  (pr = [], NoChildBirth r)
noRightBirths RegistrationCorrespondenceEnd _ _ _ = (Refl, \_, _, _, seen => case seen of _ impossible)
noRightBirths (SkipLeftNonRegistration _ edge tail _ _ rest) empty none openRight =
  noRightBirths rest empty (\c, p, k, seen => none c p k (ActionOccursLater edge tail seen)) openRight
noRightBirths (SkipRightNonRegistration _ edge tail action ordinary rest) empty none openRight =
  case noRightBirths rest empty none (\n => noUnloadTail (openRight n)) of
    (done, noneRight) => (done, \c, p, k, seen => case seen of
      ActionOccursHere _ _ exact => absurd (trans (sym ordinary)
        (cong isGeneratedRegistrationAction (trans (sym action) exact)))
      ActionOccursLater _ _ later => noneRight c p k later)
noRightBirths (DiscardLeftDeletedRegistration edge tail exact _ _) _ none _ =
  void (none _ _ _ (ActionOccursHere edge tail exact))
noRightBirths (QueueLeftGeneratedRegistration edge tail exact _ _) _ none _ =
  void (none _ _ _ (ActionOccursHere edge tail exact))
noRightBirths (MatchLeftWithPendingRight edge tail exact _ _ _ _ _ _) _ none _ =
  void (none _ _ _ (ActionOccursHere edge tail exact))
noRightBirths (DiscardRightDeletedRegistration edge tail _ discarded _) _ _ openRight =
  void (unloadCannotOccur (noUnloadTail (openRight _)) (deletedParentEpisodeCloses discarded))
noRightBirths (QueueRightGeneratedRegistration _ _ _ _ rest) empty none openRight =
  case fst (noRightBirths rest empty none (\n => noUnloadTail (openRight n))) of
    Refl impossible
noRightBirths (MatchRightWithPendingLeft _ _ _ _ prior event suffix _ _) empty _ _ =
  void (pendingNotEmpty prior {event} {tail = suffix} empty)

||| No historical bijection works, regardless of how its unused stamps or
||| the endpoint name map are chosen. The parent of the one unmatched birth
||| never unloads, so this birth cannot be discarded by the scanner.
export
0 bareRegistrationTreeRefuted : (0 rho : RegistrationGenerationBijection Nat) ->
  Not (RegistrationCorrespondenceByGeneration names rho left right)
bareRegistrationTreeRefuted _ tree =
  snd (noRightBirths (generationTraceCorrespondence tree) Refl noBirthOnLeft rightNoUnload)
    1 0 leaf (ActionOccursLater insert _ (ActionOccursLater begin _ (ActionOccursHere child _ Refl)))

private
0 noKeyTotal : {0 first, end : Cut} -> (0 tape : Transitions first end) ->
  TraceComponentsTotal names keys tape
noKeyTotal NoTransitions = TraceComponentsTotalEnd
noKeyTotal (MoreTransitions edge tail) = TraceComponentsTotalStep edge tail
  (\_, _, _, k, _ => absurd k) (noKeyTotal tail)

private
0 alignedLeft : AlignedTransitions Nat Void Unit Void (const Unit) names keys left
alignedLeft = AlignedStep (OInsert 0 Root registrar) OInsertTag Refl _
  (AlignedStep (LBegin 0) LBeginTag Refl _
    (AlignedStep (LAdvance 0) LFinishTag Refl _ AlignedEnd))

private
0 alignedRight : AlignedTransitions Nat Void Unit Void (const Unit) names keys right
alignedRight = AlignedStep (OInsert 0 Root registrar) OInsertTag Refl _
  (AlignedStep (LBegin 0) LBeginTag Refl _
    (AlignedStep (OInsert 1 (ChildOf 0) leaf) OInsertTag Refl _
      (AlignedStep (LAdvance 0) LFinishTag Refl _
        (AlignedStep (ORetire 1) ORetireTag Refl _ AlignedEnd))))

||| The proposed Theorem 73 input derivation (2354–2361), including dictionary
||| alignment as in the actual order-free wrappers. No conclusion of the
||| existing theorems is weakened or changed.
public export
0 BareInputDerivation : (name, key, world, error : Type) -> (value : key -> Type) -> Type
BareInputDerivation name key world error value =
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {0 initial, leftEnd, rightEnd : SystemState name key value world error} ->
  (left : Transitions initial leftEnd) -> (right : Transitions initial rightEnd) ->
  (0 empty : bindings (registry initial) = []) ->
  (0 wellFormed : registryWellFormed @{nameEq} @{keyEq} initial = True) ->
  (0 alignedL : AlignedTransitions name key world error value nameEq keyEq left) ->
  (0 alignedR : AlignedTransitions name key world error value nameEq keyEq right) ->
  (0 freshL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 freshR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 disciplineL : RegistrationDiscipline protocol nameEq left) ->
  (0 disciplineR : RegistrationDiscipline protocol nameEq right) ->
  (0 totalL : TraceComponentsTotal nameEq keyEq left) ->
  (0 totalR : TraceComponentsTotal nameEq keyEq right) ->
  (0 independentL : TraceIndependent name key world error value keyEq left) ->
  (0 independentR : TraceIndependent name key world error value keyEq right) ->
  (0 quietL : quiet @{nameEq} @{keyEq} leftEnd = True) ->
  (0 quietR : quiet @{nameEq} @{keyEq} rightEnd = True) ->
  (0 healthyL : noFailedFibers leftEnd = True) ->
  (0 healthyR : noFailedFibers rightEnd = True) ->
  SameExternalOrchestration nameEq left right ->
  (matched : SameOrchestrationModuloGenerated nameEq keyEq left right **
    GeneratedOrchestrationPaired name key world error value nameEq left right
      (generatedGenerationBijection matched))

||| The same tagged Finish can occur with or without the explicit child
||| insertion. Both finishes succeed; native independence sees the same Unit
||| ambient and empty tables, not whether the licensed child was inserted.
export
0 bareInputDerivationRefuted : Not (BareInputDerivation Nat Void Unit Void (const Unit))
bareInputDerivationRefuted derive =
  case derive names keys protocol left right Refl Refl alignedLeft alignedRight
    (rawUnique left leftSite) (rawUnique right rightSite) leftDisc rightDisc
    (noKeyTotal left) (noKeyTotal right) noKeyIndependent noKeyIndependent Refl Refl Refl Refl sameRoots of
      (matching ** _) => bareRegistrationTreeRefuted (generatedGenerationBijection matching)
        (generatedRegistrationTree matching)
