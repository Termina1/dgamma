module DGamma.CP5Theorem73BareCounterexample

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5CanonicalLeafProtocol
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5Theorem73Bare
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
identityStage : Nat -> StepEffect Void (const Unit) Unit Void [] emptySpec
identityStage tag = MkStepEffect (Just tag) (\_, s => Right (s, id)) recover
  where
    0 recover : {auto keyEq : DecEq Void} -> (inputs : DepValues Void (const Unit) []) ->
      (before, after : LocalState Void (const Unit) Unit emptySpec) ->
      (undo : LocalState Void (const Unit) Unit emptySpec -> LocalState Void (const Unit) Unit emptySpec) ->
      Right (before, id) = Right (after, undo) -> normalizeLocal emptySpec before = before ->
      undo (normalizeLocal emptySpec after) = before
    recover NoDepValues before _ _ Refl canonical = canonical

private
stage : StepEffect Void (const Unit) Unit Void [] emptySpec
stage = identityStage 0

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
0 rawUnique : {0 end : Cut} -> (whereBorn : Nat -> Nat) -> (0 tape : Transitions origin end) ->
  ((site, actor : Nat) -> rawInsertionNameAt Nat Void Unit Void (const Unit) site tape = Just actor ->
    site = whereBorn actor) ->
  UniqueRawNameInsertions Nat Void Unit Void (const Unit) names keys tape
rawUnique _ tape identify = MkUniqueRawNameInsertions (\actor, p, q, c, d, x, y =>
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
    (rawUnique insertionSite left leftSite) (rawUnique insertionSite right rightSite) leftDisc rightDisc
    (noKeyTotal left) (noKeyTotal right) noKeyIndependent noKeyIndependent Refl Refl Refl Refl sameRoots of
      (matching ** _) => bareRegistrationTreeRefuted (generatedGenerationBijection matching)
        (generatedRegistrationTree matching)

private
0 generatedBirthCount : {0 first, end : Cut} -> Transitions first end -> Nat
generatedBirthCount NoTransitions = 0
generatedBirthCount (MoreTransitions edge rest) =
  if isGeneratedRegistrationAction (transitionAction edge)
    then S (generatedBirthCount rest)
    else generatedBirthCount rest

private
0 lengthKept : {0 a : Type} -> (prior : List a) -> (0 event : a) -> (0 later : List a) ->
  length (prior ++ (event :: later)) = S (length (prior ++ later))
lengthKept [] _ _ = Refl
lengthKept (_ :: rest) event later = cong S (lengthKept rest event later)

||| If neither tape unloads, the scanner must retain every generated birth.
||| Counting pending events on both sides makes the invariant independent of
||| scan schedule and of all the generation and component equalities.
private
0 scannerCountsWithoutUnload :
  {0 firstL, finalL, firstR, finalR : Cut} ->
  {0 l : Transitions firstL finalL} -> {0 r : Transitions firstR finalR} ->
  {0 ol, or : Nat} -> {0 il, fl, ir, fr : RegistrationIndexState Nat} ->
  {0 rho : RegistrationGenerationBijection Nat} ->
  {0 pl, pr : List (RegistrationEvent Nat Void Unit Void (const Unit))} ->
  RegistrationTraceCorrespondence names rho ol il l fl or ir r fr pl pr ->
  ((actor : Nat) -> NoParentUnload actor l) ->
  ((actor : Nat) -> NoParentUnload actor r) ->
  generatedBirthCount l + length pl = generatedBirthCount r + length pr
scannerCountsWithoutUnload RegistrationCorrespondenceEnd _ _ = Refl
scannerCountsWithoutUnload (SkipLeftNonRegistration _ _ _ exact ordinary rest) noL noR =
  rewrite exact in rewrite ordinary in
    scannerCountsWithoutUnload rest (\actor => noUnloadTail (noL actor)) noR
scannerCountsWithoutUnload (SkipRightNonRegistration _ _ _ exact ordinary rest) noL noR =
  rewrite exact in rewrite ordinary in
    scannerCountsWithoutUnload rest noL (\actor => noUnloadTail (noR actor))
scannerCountsWithoutUnload (DiscardLeftDeletedRegistration _ _ _ discarded _) noL _ =
  void (unloadCannotOccur (noUnloadTail (noL _)) (deletedParentEpisodeCloses discarded))
scannerCountsWithoutUnload (DiscardRightDeletedRegistration _ _ _ discarded _) _ noR =
  void (unloadCannotOccur (noUnloadTail (noR _)) (deletedParentEpisodeCloses discarded))
scannerCountsWithoutUnload {pl} (QueueLeftGeneratedRegistration _ tail exact _ rest) noL noR =
  rewrite exact in trans (plusSuccRightSucc (generatedBirthCount tail) (length pl))
    (scannerCountsWithoutUnload rest (\actor => noUnloadTail (noL actor)) noR)
scannerCountsWithoutUnload {pr} (QueueRightGeneratedRegistration _ tail exact _ rest) noL noR =
  rewrite exact in trans
    (scannerCountsWithoutUnload rest noL (\actor => noUnloadTail (noR actor)))
    (sym (plusSuccRightSucc (generatedBirthCount tail) (length pr)))
scannerCountsWithoutUnload {r} (MatchLeftWithPendingRight _ _ exact _ prior event later _ rest) noL noR =
  rewrite exact in trans
    (cong S (scannerCountsWithoutUnload rest (\actor => noUnloadTail (noL actor)) noR))
    (trans (plusSuccRightSucc (generatedBirthCount r) (length (prior ++ later)))
      (cong (plus (generatedBirthCount r)) (sym (lengthKept prior event later))))
scannerCountsWithoutUnload {l} (MatchRightWithPendingLeft _ _ exact _ prior event later _ rest) noL noR =
  rewrite exact in trans
    (cong (plus (generatedBirthCount l)) (lengthKept prior event later))
    (trans (sym (plusSuccRightSucc (generatedBirthCount l) (length (prior ++ later))))
      (cong S (scannerCountsWithoutUnload rest noL (\actor => noUnloadTail (noR actor)))))

private
nestedRoot : Component Void (const Unit) Unit Void
nestedRoot = MkComponent emptySpec emptySpec [identityStage 1]

private
nestedCatalog : Nat -> Maybe (Component Void (const Unit) Unit Void)
nestedCatalog Z = Just leaf
nestedCatalog (S Z) = Just registrar
nestedCatalog (S (S _)) = Nothing

private
nestedTagRank : Maybe Nat -> Maybe Nat
nestedTagRank = map (minus 1)

private
nestedRank : Component Void (const Unit) Unit Void -> Maybe Nat
nestedRank (MkComponent _ _ []) = Just 2
nestedRank (MkComponent _ _ [step]) = nestedTagRank (registrationYieldTag step)
nestedRank (MkComponent _ _ (_ :: _ :: _)) = Nothing

private
0 noElemNil : {0 a : Type} -> {0 x : a} -> Elem x [] -> Void
noElemNil Here impossible
noElemNil (There _) impossible

private
0 singletonElement : {0 a : Type} -> {0 x, y : a} -> Elem x [y] -> y = x
singletonElement Here = Refl
singletonElement (There later) = void (noElemNil later)

private
0 nothingNotSelected : {0 a : Type} -> {0 x : a} -> Nothing = Just x -> Void
nothingNotSelected Refl impossible

private
0 transportLT : {0 a, b, p, c : Nat} -> a = p -> b = c -> LT a b -> LT p c
transportLT Refl Refl ordered = ordered

private
0 nestedRankLower : (tag, p, c : Nat) -> (child : Component Void (const Unit) Unit Void) ->
  nestedTagRank (Just tag) = Just p -> nestedRank child = Just c ->
  nestedCatalog tag = Just child -> LT p c
nestedRankLower Z _ _ _ pRank cRank accepted =
  transportLT (justInjective pRank)
    (justInjective (trans (cong nestedRank (justInjective accepted)) cRank))
    (LTESucc (LTESucc LTEZero))
nestedRankLower (S Z) _ _ _ pRank cRank accepted =
  transportLT (justInjective pRank)
    (justInjective (trans (cong nestedRank (justInjective accepted)) cRank))
    (LTESucc LTEZero)
nestedRankLower (S (S _)) _ _ _ _ _ accepted = void (nothingNotSelected accepted)

private
0 nestedYieldRanks : (parent, child : Component Void (const Unit) Unit Void) ->
  (step : StepEffect Void (const Unit) Unit Void
    (dependencies (componentDependencies parent)) (componentProvisions parent)) ->
  (tag, p, c : Nat) -> Elem step (componentProgram parent) ->
  nestedRank parent = Just p -> nestedRank child = Just c ->
  registrationYieldTag step = Just tag -> nestedCatalog tag = Just child -> LT p c
nestedYieldRanks (MkComponent _ _ []) _ _ _ _ _ present _ _ _ _ = void (noElemNil present)
nestedYieldRanks (MkComponent _ _ (_ :: _ :: _)) _ _ _ _ _ _ pRank _ _ _ = void (nothingNotSelected pRank)
nestedYieldRanks (MkComponent _ _ [cursor]) child step tag p c present pRank cRank yields accepted =
  nestedRankLower tag p c child
    (trans (sym (cong nestedTagRank (trans (cong registrationYieldTag (singletonElement present)) yields))) pRank)
    cRank accepted

private
nestedProtocol : RegistrationProtocol Void (const Unit) Unit Void
nestedProtocol = MkRegistrationProtocol nestedCatalog nestedRank nestedYieldRanks
  (\_, _, _, _, _, _, k, _, _ => absurd k)

private
Row : Type
Row = Fiber Nat Void (const Unit) Unit Void

||| Use explicit row updates for the fixture cuts rather than nesting calls
||| to the checked evaluator in the indices of successive transitions.
private
0 updateCut : Cut -> Nat -> Row -> Cut
updateCut old n row = MkSystemState () (replaceBinding @{names} n row (registry old))

private
0 birthCut : (old : Cut) -> (n : Nat) -> Parent Nat -> Component Void (const Unit) Unit Void ->
  lookupBinding @{names} n (registry old) = Nothing -> Cut
birthCut old n parent component absent = MkSystemState ()
  (insertBinding @{names} n (freshFiber component parent) (registry old) absent)

private
0 finishedRow : List (StepEffect Void (const Unit) Unit Void [] emptySpec) -> Parent Nat -> Row
finishedRow program parent = MkFiber (MkComponent emptySpec emptySpec program) parent False
  (restrictOwnedPreservingOrder @{keys} emptySpec emptyContext)
  (Active (pushLocalUndo @{keys} emptySpec id id) EmptyView)

private
0 fromRaw : {0 before, after : Cut} -> (action : Label) -> (tag : RuleTag) ->
  applyAction @{names} @{keys} action before = Just (tag, after) ->
  registryWellFormed @{names} @{keys} after = True ->
  checkedApplyAction @{names} @{keys} action before = Just (tag, after)
fromRaw _ _ ran valid = rewrite ran in rewrite valid in Refl

private
0 nestedInserted : Cut
nestedInserted = birthCut origin 0 Root nestedRoot Refl

private
0 nestedLoading : Cut
nestedLoading = updateCut nestedInserted 0 (MkFiber nestedRoot Root False emptyOwned
  (Reloading [identityStage 1] id EmptyView))

private
0 nestedChildBorn : Cut
nestedChildBorn = birthCut nestedLoading 1 (ChildOf 0) registrar Refl

private
0 nestedRootActive : Cut
nestedRootActive = updateCut nestedChildBorn 0 (finishedRow [identityStage 1] Root)

private
0 nestedLeftEnd : Cut
nestedLeftEnd = updateCut nestedRootActive 1 (retireFiber (freshFiber registrar (ChildOf 0)))

private
0 nestedChildLoading : Cut
nestedChildLoading = updateCut nestedRootActive 1 (MkFiber registrar (ChildOf 0) False emptyOwned
  (Reloading [stage] id EmptyView))

private
0 grandchildBorn : Cut
grandchildBorn = birthCut nestedChildLoading 2 (ChildOf 1) leaf Refl

private
0 nestedChildActive : Cut
nestedChildActive = updateCut grandchildBorn 1 (finishedRow [stage] (ChildOf 0))

private
0 grandchildLoading : Cut
grandchildLoading = updateCut nestedChildActive 2 (MkFiber leaf (ChildOf 1) False emptyOwned
  (Reloading [] id EmptyView))

private
0 nestedRightEnd : Cut
nestedRightEnd = updateCut grandchildLoading 2 (MkFiber leaf (ChildOf 1) False emptyOwned
  (Active id EmptyView))

private
0 nestedInsert : Transition origin nestedInserted
nestedInsert = Fired names keys (OInsert 0 Root nestedRoot) OInsertTag Refl

private
0 nestedBegin : Transition nestedInserted nestedLoading
nestedBegin = Fired names keys (LBegin 0) LBeginTag Refl

private
0 nestedChildInsert : Transition nestedLoading nestedChildBorn
nestedChildInsert = Fired names keys (OInsert 1 (ChildOf 0) registrar) OInsertTag Refl

private
0 nestedRootFinish : Transition nestedChildBorn nestedRootActive
nestedRootFinish = Fired names keys (LAdvance 0) LFinishTag Refl

private
0 nestedRetire : Transition nestedRootActive nestedLeftEnd
nestedRetire = Fired names keys (ORetire 1) ORetireTag Refl

private
0 nestedChildBegin : Transition nestedRootActive nestedChildLoading
nestedChildBegin = Fired names keys (LBegin 1) LBeginTag Refl

private
0 grandchildInsert : Transition nestedChildLoading grandchildBorn
grandchildInsert = Fired names keys (OInsert 2 (ChildOf 1) leaf) OInsertTag Refl

private
0 nestedChildFinishEquation : checkedApplyAction @{names} @{keys} (LAdvance 1) grandchildBorn = Just (LFinishTag, nestedChildActive)
nestedChildFinishEquation = fromRaw {before = grandchildBorn, after = nestedChildActive} (LAdvance 1) LFinishTag Refl Refl

private
0 nestedChildFinish : Transition grandchildBorn nestedChildActive
nestedChildFinish = Fired names keys (LAdvance 1) LFinishTag nestedChildFinishEquation

private
0 grandchildBeginEquation : checkedApplyAction @{names} @{keys} (LBegin 2) nestedChildActive = Just (LBeginTag, grandchildLoading)
grandchildBeginEquation = fromRaw {before = nestedChildActive, after = grandchildLoading} (LBegin 2) LBeginTag Refl Refl

private
0 grandchildBegin : Transition nestedChildActive grandchildLoading
grandchildBegin = Fired names keys (LBegin 2) LBeginTag grandchildBeginEquation

private
0 grandchildFinishEquation : checkedApplyAction @{names} @{keys} (LAdvance 2) grandchildLoading = Just (LFinishTag, nestedRightEnd)
grandchildFinishEquation = fromRaw {before = grandchildLoading, after = nestedRightEnd} (LAdvance 2) LFinishTag Refl Refl

private
0 grandchildFinish : Transition grandchildLoading nestedRightEnd
grandchildFinish = Fired names keys (LAdvance 2) LFinishTag grandchildFinishEquation

private
0 nestedPrefix : {0 end : Cut} -> Transitions nestedRootActive end -> Transitions origin end
nestedPrefix tail = MoreTransitions nestedInsert (MoreTransitions nestedBegin
  (MoreTransitions nestedChildInsert (MoreTransitions nestedRootFinish tail)))

private
0 nestedLeft : Transitions origin nestedLeftEnd
nestedLeft = nestedPrefix (MoreTransitions nestedRetire NoTransitions)

private
0 afterGrandchild : Transitions grandchildBorn nestedRightEnd
afterGrandchild = MoreTransitions nestedChildFinish
  (MoreTransitions grandchildBegin (MoreTransitions grandchildFinish NoTransitions))

private
0 nestedRight : Transitions origin nestedRightEnd
nestedRight = nestedPrefix (MoreTransitions nestedChildBegin
  (MoreTransitions grandchildInsert afterGrandchild))

private
0 finishOnly : RuleTag -> Bool
finishOnly OInsertTag = False
finishOnly ORetireTag = False
finishOnly ORemoveTag = False
finishOnly LBeginTag = False
finishOnly LIterTag = False
finishOnly LFinishTag = True
finishOnly LDivertTag = False
finishOnly LRaiseTag = False
finishOnly LLeaveTag = False
finishOnly LUnloadTag = False

private
0 cleanAction : Label -> RuleTag -> Bool
cleanAction (OInsert _ _ _) _ = True
cleanAction (ORetire _) _ = True
cleanAction (ORemove _) _ = False
cleanAction (LBegin _) _ = True
cleanAction (LAdvance _) tag = finishOnly tag
cleanAction (LDivert _) _ = False
cleanAction (LLeave _) _ = False
cleanAction (LUnload _) _ = False

private
0 cleanTrace : {0 first, end : Cut} -> Transitions first end -> Bool
cleanTrace NoTransitions = True
cleanTrace (MoreTransitions edge rest) =
  cleanAction (transitionAction edge) (transitionTag edge) && cleanTrace rest

private
0 falseNotTrue : False = True -> Void
falseNotTrue Refl impossible

private
0 cleanNoUnload : {0 first, end : Cut} -> (0 tape : Transitions first end) ->
  cleanTrace tape = True -> (actor : Nat) -> NoParentUnload actor tape
cleanNoUnload NoTransitions _ _ = NoParentUnloadEnd
cleanNoUnload (MoreTransitions head rest) clean actor =
  NoParentUnloadStep head rest
    (\unload => falseNotTrue (trans (sym (cong (\act => cleanAction act (transitionTag head)) unload))
      (boolAndLeft _ _ clean)))
    (cleanNoUnload rest (boolAndRight _ _ clean) actor)

private
0 cleanStepNoRecovery : {0 first, end : Cut} -> {0 actor : Nat} ->
  (0 edge : Transition first end) -> cleanAction (transitionAction edge) (transitionTag edge) = True ->
  ParentRecoveryStep actor edge -> Void
cleanStepNoRecovery edge good (ParentLeaves exact) =
  falseNotTrue (trans (sym (cong (\act => cleanAction act (transitionTag edge)) exact)) good)
cleanStepNoRecovery edge good (ParentDivertsBefore exact) =
  falseNotTrue (trans (sym (cong (\act => cleanAction act (transitionTag edge)) exact)) good)
cleanStepNoRecovery _ good (ParentDivertsAfter exact tag) =
  falseNotTrue (trans (sym (cong2 cleanAction exact tag)) good)
cleanStepNoRecovery _ good (ParentRaises exact tag) =
  falseNotTrue (trans (sym (cong2 cleanAction exact tag)) good)

private
0 cleanNoRecovery : {0 first, end : Cut} -> (0 tape : Transitions first end) ->
  cleanTrace tape = True -> (actor : Nat) -> NoParentRecovery actor tape
cleanNoRecovery NoTransitions _ actor = NoParentRecoveryEnd
cleanNoRecovery (MoreTransitions edge rest) good actor =
  NoParentRecoveryStep edge rest (cleanStepNoRecovery edge (boolAndLeft _ _ good))
    (cleanNoRecovery rest (boolAndRight _ _ good) actor)

private
0 rootYield : ParentRegistrationYield nestedProtocol names 0 registrar nestedLoading
rootYield = MkParentRegistrationYield _ Refl (identityStage 1) [] id EmptyView Refl Here 0 1 Refl Refl 1 Refl Refl

private
0 grandchildYield : ParentRegistrationYield nestedProtocol names 1 leaf nestedChildLoading
grandchildYield = MkParentRegistrationYield _ Refl stage [] id EmptyView Refl Here 1 2 Refl Refl 0 Refl Refl

private
0 nestedPrefixDisc : {0 end : Cut} -> {0 tape : Transitions nestedRootActive end} ->
  cleanTrace tape = True -> RegistrationDiscipline nestedProtocol names tape ->
  RegistrationDiscipline nestedProtocol names (nestedPrefix tape)
nestedPrefixDisc {tape} clean tailDisc = RegistrationDisciplineStep nestedInsert _ (0 ** Refl)
  (RegistrationDisciplineStep nestedBegin _ ()
    (RegistrationDisciplineStep nestedChildInsert _
      (rootYield, ParentDoesNotRecover (cleanNoRecovery (MoreTransitions nestedRootFinish tape) clean 0))
      (RegistrationDisciplineStep nestedRootFinish _ () tailDisc)))

private
0 nestedLeftDisc : RegistrationDiscipline nestedProtocol names nestedLeft
nestedLeftDisc = nestedPrefixDisc Refl (RegistrationDisciplineStep nestedRetire _ () RegistrationDisciplineEnd)

private
0 nestedRightDisc : RegistrationDiscipline nestedProtocol names nestedRight
nestedRightDisc = nestedPrefixDisc Refl
  (RegistrationDisciplineStep nestedChildBegin _ ()
    (RegistrationDisciplineStep grandchildInsert _
      (grandchildYield, ParentDoesNotRecover (cleanNoRecovery afterGrandchild Refl 1))
      (RegistrationDisciplineStep nestedChildFinish _ ()
        (RegistrationDisciplineStep grandchildBegin _ ()
          (RegistrationDisciplineStep grandchildFinish _ () RegistrationDisciplineEnd)))))

private
0 nestedPrefixAligned : {0 end : Cut} -> {0 tape : Transitions nestedRootActive end} ->
  AlignedTransitions Nat Void Unit Void (const Unit) names keys tape ->
  AlignedTransitions Nat Void Unit Void (const Unit) names keys (nestedPrefix tape)
nestedPrefixAligned tail = AlignedStep (OInsert 0 Root nestedRoot) OInsertTag Refl _
  (AlignedStep (LBegin 0) LBeginTag Refl _
    (AlignedStep (OInsert 1 (ChildOf 0) registrar) OInsertTag Refl _
      (AlignedStep (LAdvance 0) LFinishTag Refl _ tail)))

private
0 nestedLeftAligned : AlignedTransitions Nat Void Unit Void (const Unit) names keys nestedLeft
nestedLeftAligned = nestedPrefixAligned (AlignedStep (ORetire 1) ORetireTag Refl _ AlignedEnd)

private
0 nestedRightAligned : AlignedTransitions Nat Void Unit Void (const Unit) names keys nestedRight
nestedRightAligned = nestedPrefixAligned
  (AlignedStep (LBegin 1) LBeginTag Refl _
    (AlignedStep (OInsert 2 (ChildOf 1) leaf) OInsertTag Refl _
      (AlignedStep (LAdvance 1) LFinishTag nestedChildFinishEquation _
        (AlignedStep (LBegin 2) LBeginTag grandchildBeginEquation _
          (AlignedStep (LAdvance 2) LFinishTag grandchildFinishEquation _ AlignedEnd)))))

private
0 nestedChildInternal : RootOrchestrationStep names nestedChildInsert -> Void
nestedChildInternal (RootInsertStep Refl) impossible
nestedChildInternal (RootRetireStep _ _ _ Refl) impossible
nestedChildInternal (RootRemoveStep _ _ _ Refl) impossible

private
0 grandchildInternal : RootOrchestrationStep names grandchildInsert -> Void
grandchildInternal (RootInsertStep Refl) impossible
grandchildInternal (RootRetireStep _ _ _ Refl) impossible
grandchildInternal (RootRemoveStep _ _ _ Refl) impossible

private
0 nestedRetireInternal : RootOrchestrationStep names nestedRetire -> Void
nestedRetireInternal (RootInsertStep Refl) impossible
nestedRetireInternal (RootRemoveStep _ _ _ Refl) impossible
nestedRetireInternal (RootRetireStep {n} fiber found root shape) =
  case sym (cong actionOwner shape) of
    atOne => case trans (cong fiberParent (justInjective (replace
      {p = \actor => lookupFiber @{names} actor (registry nestedRootActive) = Just fiber}
      atOne found))) root of
        Refl impossible

private
0 nestedSameRoots : SameExternalOrchestration names nestedLeft nestedRight
nestedSameRoots = MatchExternalInput (OInsert 0 Root nestedRoot) nestedInsert _ (RootInsertStep Refl)
  nestedInsert _ (RootInsertStep Refl) Refl Refl
  (SkipLeftInternal nestedBegin _ (lifecycleInternal nestedBegin Refl)
    (SkipLeftInternal nestedChildInsert _ nestedChildInternal
      (SkipLeftInternal nestedRootFinish _ (lifecycleInternal nestedRootFinish Refl)
        (SkipLeftInternal nestedRetire _ nestedRetireInternal
          (SkipRightInternal nestedBegin _ (lifecycleInternal nestedBegin Refl)
            (SkipRightInternal nestedChildInsert _ nestedChildInternal
              (SkipRightInternal nestedRootFinish _ (lifecycleInternal nestedRootFinish Refl)
                (SkipRightInternal nestedChildBegin _ (lifecycleInternal nestedChildBegin Refl)
                  (SkipRightInternal grandchildInsert _ grandchildInternal
                    (SkipRightInternal nestedChildFinish _ (lifecycleInternal nestedChildFinish Refl)
                      (SkipRightInternal grandchildBegin _ (lifecycleInternal grandchildBegin Refl)
                        (SkipRightInternal grandchildFinish _ (lifecycleInternal grandchildFinish Refl)
                          SameExternalOrchestrationEnd))))))))))))

private
nestedInsertionSite : Nat -> Nat
nestedInsertionSite Z = Z
nestedInsertionSite (S Z) = 2
nestedInsertionSite (S (S _)) = 5

private
0 nestedLeftSite : (site, actor : Nat) ->
  rawInsertionNameAt Nat Void Unit Void (const Unit) site nestedLeft = Just actor -> site = nestedInsertionSite actor
nestedLeftSite Z _ found = rewrite sym (justInjective found) in Refl
nestedLeftSite (S Z) _ Refl impossible
nestedLeftSite (S (S Z)) _ found = rewrite sym (justInjective found) in Refl
nestedLeftSite (S (S (S Z))) _ Refl impossible
nestedLeftSite (S (S (S (S Z)))) _ Refl impossible
nestedLeftSite (S (S (S (S (S _))))) _ Refl impossible

private
0 nestedRightSite : (site, actor : Nat) ->
  rawInsertionNameAt Nat Void Unit Void (const Unit) site nestedRight = Just actor -> site = nestedInsertionSite actor
nestedRightSite Z _ found = rewrite sym (justInjective found) in Refl
nestedRightSite (S Z) _ Refl impossible
nestedRightSite (S (S Z)) _ found = rewrite sym (justInjective found) in Refl
nestedRightSite (S (S (S Z))) _ Refl impossible
nestedRightSite (S (S (S (S Z)))) _ Refl impossible
nestedRightSite (S (S (S (S (S Z))))) _ found = rewrite sym (justInjective found) in Refl
nestedRightSite (S (S (S (S (S (S Z)))))) _ Refl impossible
nestedRightSite (S (S (S (S (S (S (S Z))))))) _ Refl impossible
nestedRightSite (S (S (S (S (S (S (S (S Z)))))))) _ Refl impossible
nestedRightSite (S (S (S (S (S (S (S (S (S _))))))))) _ Refl impossible

private
0 nestedLeftTaken : RegistrationsTaken nestedProtocol names nestedLeft
nestedLeftTaken = Refl

private
0 nestedRightTaken : RegistrationsTaken nestedProtocol names nestedRight
nestedRightTaken = Refl

private
0 nestedBirthCountsDiffer : generatedBirthCount nestedLeft + 0 =
  generatedBirthCount nestedRight + 0 -> Void
nestedBirthCountsDiffer Refl impossible

||| Both traces complete the root's tagged iteration and take its child
||| birth. Only the left retires that child before it begins. On the right,
||| the child completes a tagged iteration of its own and the grandchild
||| finishes too. Since neither trace unloads, the scanner must retain one
||| birth on the left and two on the right, independently of the chosen map.
export
0 faithfulNestedTreeRefuted : (0 rho : RegistrationGenerationBijection Nat) ->
  Not (RegistrationCorrespondenceByGeneration names rho nestedLeft nestedRight)
faithfulNestedTreeRefuted _ tree = nestedBirthCountsDiffer
  (scannerCountsWithoutUnload (generationTraceCorrespondence tree)
    (cleanNoUnload nestedLeft Refl) (cleanNoUnload nestedRight Refl))

||| Yield stability fixes what an iteration registers when it runs, not
||| whether its generated registrar is allowed to activate. Same generated
||| controls cannot be left until after the tree has been derived. This
||| rejects that proof split, not the paper's claim with comparable generated
||| orchestration commands (Thm. 73 proof, lines 2354–2361).
export
0 registrationTreesCorrespondRefuted : Not (RegistrationTreesCorrespond Nat Void Unit Void (const Unit))
registrationTreesCorrespondRefuted derive = reject
  (derive names keys nestedProtocol {initial = origin, leftEnd = nestedLeftEnd, rightEnd = nestedRightEnd}
    nestedLeft nestedRight Refl Refl nestedLeftAligned nestedRightAligned
    (rawUnique nestedInsertionSite nestedLeft nestedLeftSite)
    (rawUnique nestedInsertionSite nestedRight nestedRightSite)
    nestedLeftDisc nestedRightDisc (noKeyTotal nestedLeft) (noKeyTotal nestedRight)
    noKeyIndependent noKeyIndependent Refl Refl Refl Refl nestedSameRoots nestedLeftTaken nestedRightTaken)
  where
    0 reject : (rho : RegistrationGenerationBijection Nat **
      (ExternalRootBirthCorrespondence rho 0 nestedLeft 0 nestedRight,
       RegistrationCorrespondenceByGeneration names rho nestedLeft nestedRight)) -> Void
    reject (rho ** (_, tree)) = faithfulNestedTreeRefuted rho tree
