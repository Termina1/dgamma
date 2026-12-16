module DGamma.CP5NativeCandidateOpenings

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R7LocateObservedAction
import DGamma.CP5L3R36NativeActionOccurs
import DGamma.CP5NativeCandidateScan
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

private
0 noLaterBegin :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
  (actor : name) -> AlignedTransitions name key world error value ne ke tape -> NoParentUnload actor tape ->
  installedAt @{ne} actor start = True -> ActionOccurs (LBegin actor) tape -> Void
noLaterBegin actor AlignedEnd NoParentUnloadEnd _ found impossible
noLaterBegin {ne} {ke} {start} actor (AlignedStep {middle} action tag checked rest aligned) (NoParentUnloadStep _ _ notClose noUnload)
    installedNow (ActionOccursHere _ _ label) = beginImpossible action tag checked label
  where
    0 beginImpossible : (observed : Action name key value world error) -> (rule : RuleTag) ->
      checkedApplyAction @{ne} @{ke} observed start = Just (rule, middle) -> observed = LBegin actor -> Void
    beginImpossible _ rule checked Refl = absurd
      (trans (sym (fst (snd (lBeginBoundary ne ke actor start middle rule checked)))) installedNow)
noLaterBegin {ne} {ke} {start} actor (AlignedStep {middle} action tag checked rest aligned) (NoParentUnloadStep _ _ notClose noUnload)
    installedNow (ActionOccursLater _ _ later) =
  continue action tag checked notClose (installationEvolutionStep ne ke actor action tag start middle checked)
  where
    0 continue : (observed : Action name key value world error) -> (rule : RuleTag) ->
      checkedApplyAction @{ne} @{ke} observed start = Just (rule, middle) ->
      Not (observed = LUnload actor) -> InstallationEvolution name key world error value ne ke actor start middle observed rule -> Void
    continue _ _ _ _ (RemainedUninstalled absent _) = absurd (trans (sym absent) installedNow)
    continue _ _ _ _ (RemainedInstalled _ next) = noLaterBegin actor aligned noUnload next later
    continue _ _ checked _ OpenedInstallation = absurd
      (trans (sym (fst (snd (lBeginBoundary ne ke actor start middle LBeginTag checked)))) installedNow)
    continue _ _ _ notClose ClosedInstallation = notClose Refl
private
0 afterBeginInstalled :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {start, cut : SystemState name key value world error} -> (actor : name) ->
  (observed : Action name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{ne} @{ke} observed start = Just (tag, cut) -> observed = LBegin actor -> installedAt @{ne} actor cut = True
afterBeginInstalled {ne} {ke} {start} {cut} actor _ tag checked Refl = snd (snd (lBeginBoundary ne ke actor start cut tag checked))

private
0 headExcludesLaterBegin :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {start, cut, end : SystemState name key value world error} -> (actor : name) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{ne} @{ke} action start = Just (tag, cut) -> action = LBegin actor ->
  (tail : Transitions cut end) -> AlignedTransitions name key world error value ne ke tail -> NoParentUnload actor tail ->
  (site : Nat) -> rawClosingActionAt name key world error value site tail = Just (LBegin actor) -> Void
headExcludesLaterBegin actor action tag checked exact tail aligned noUnload site found =
  case l3r7LocateObservedAction tail site (LBegin actor) found of
    (hit ** _) => noLaterBegin actor aligned noUnload (afterBeginInstalled actor action tag checked exact) (l3r36NativeActionOccurs hit)

private
0 uniqueBeginReadback :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {start, end : SystemState name key value world error} -> (tape : Transitions start end) ->
  AlignedTransitions name key world error value ne ke tape -> (actor : name) -> NoParentUnload actor tape ->
  (a, b : Nat) -> rawClosingActionAt name key world error value a tape = Just (LBegin actor) ->
  rawClosingActionAt name key world error value b tape = Just (LBegin actor) -> a = b
uniqueBeginReadback NoTransitions AlignedEnd actor NoParentUnloadEnd a b Refl _ impossible
uniqueBeginReadback (MoreTransitions _ _) (AlignedStep action tag checked tail aligned) actor
    (NoParentUnloadStep _ _ _ noUnload) Z Z _ _ = Refl
uniqueBeginReadback (MoreTransitions _ _) (AlignedStep action tag checked tail aligned) actor
    (NoParentUnloadStep _ _ _ noUnload) Z (S b) seen target = void (headExcludesLaterBegin actor action tag checked
      (justInjective seen) tail aligned noUnload b target)
uniqueBeginReadback (MoreTransitions _ _) (AlignedStep action tag checked tail aligned) actor
    (NoParentUnloadStep _ _ _ noUnload) (S a) Z seen target = void (headExcludesLaterBegin actor action tag checked
      (justInjective target) tail aligned noUnload a seen)
uniqueBeginReadback (MoreTransitions _ _) (AlignedStep action tag checked tail aligned) actor
    (NoParentUnloadStep _ _ _ noUnload) (S a) (S b) seen target = cong S (uniqueBeginReadback tail aligned actor noUnload a b seen target)

||| In a closing-free empty-origin tape an actor has at most one physical
||| Begin, regardless of attached orchestration and other actors' scheduling.
export
0 candidateBeginUnique :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {start, end : SystemState name key value world error} -> (tape : Transitions start end) ->
  (cap : ReplayInvariantBundle name key world error value protocol ne ke tape) ->
  (noClose : NoClosingEpisodes name key world error value ne ke tape) -> (actor : name) ->
  (first, second : LocatedActionOccurrence (LBegin actor) tape) -> locatedActionOrdinal first = locatedActionOrdinal second
candidateBeginUnique {name} {key} {world} {error} {value} tape cap noClose actor first second =
  uniqueBeginReadback tape (replayAligned cap) actor (candidateNoUnload cap noClose NoTransitions tape Refl actor)
    (locatedActionOrdinal first) (locatedActionOrdinal second)
    (rawClosingActionAtLocated name key world error value tape (LBegin actor) first)
    (rawClosingActionAtLocated name key world error value tape (LBegin actor) second)

private
data SurvivingBeginAt :
  {name, key, world, error : Type} -> {value : key -> Type} -> (actor : name) ->
  {start, end : SystemState name key value world error} -> Transitions start end -> Nat -> Type where
  SurvivingBeginHere :
    {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
    {start, cut, end : SystemState name key value world error} ->
    (edge : Transition start cut) -> (tail : Transitions cut end) ->
    (0 action : transitionAction edge = LBegin actor) -> (0 openTail : NoParentUnload actor tail) ->
    SurvivingBeginAt actor (MoreTransitions edge tail) 0
  SurvivingBeginLater :
    {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
    {start, cut, end : SystemState name key value world error} -> {site : Nat} ->
    (edge : Transition start cut) -> (tail : Transitions cut end) -> (0 later : SurvivingBeginAt actor tail site) ->
    SurvivingBeginAt actor (MoreTransitions edge tail) (S site)

private
0 survivingBeginLocation :
  {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
  (begin : LocatedActionOccurrence (LBegin actor) tape) -> NoParentUnload actor (afterActionOccurrence begin) ->
  SurvivingBeginAt actor tape (locatedActionOrdinal begin)
survivingBeginLocation {name} {key} {world} {error} {value} {actor} {tape}
    (MkLocatedActionOccurrence before cut prior edge tail action split) openTail =
  replace {p = \run => SurvivingBeginAt actor run (transitionCount prior)} split (embed prior)
  where
    0 embed : {at : SystemState name key value world error} -> (earlier : Transitions at before) ->
      SurvivingBeginAt actor (appendTransitions earlier (MoreTransitions edge tail)) (transitionCount earlier)
    embed NoTransitions = SurvivingBeginHere edge tail action openTail
    embed (MoreTransitions step rest) = SurvivingBeginLater step (appendTransitions rest (MoreTransitions edge tail)) (embed rest)

private
0 survivingBeginOccurs :
  {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} -> {site : Nat} ->
  SurvivingBeginAt actor tape site -> ActionOccurs (LBegin actor) tape
survivingBeginOccurs (SurvivingBeginHere edge tail action _) = ActionOccursHere edge tail action
survivingBeginOccurs (SurvivingBeginLater edge tail later) = ActionOccursLater edge tail (survivingBeginOccurs later)

private
0 survivingBeginsAtSameSite :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} -> {a, b : Nat} ->
  AlignedTransitions name key world error value ne ke tape -> SurvivingBeginAt actor tape a -> SurvivingBeginAt actor tape b -> a = b
survivingBeginsAtSameSite AlignedEnd (SurvivingBeginHere _ _ _ _) _ impossible
survivingBeginsAtSameSite AlignedEnd (SurvivingBeginLater _ _ _) _ impossible
survivingBeginsAtSameSite (AlignedStep action tag checked tail aligned)
    (SurvivingBeginHere _ _ _ _) (SurvivingBeginHere _ _ _ _) = Refl
survivingBeginsAtSameSite {actor} (AlignedStep action tag checked tail aligned)
    (SurvivingBeginHere _ _ atHead openTail) (SurvivingBeginLater _ _ later) =
  void (noLaterBegin actor aligned openTail (afterBeginInstalled actor action tag checked atHead) (survivingBeginOccurs later))
survivingBeginsAtSameSite {actor} (AlignedStep action tag checked tail aligned)
    (SurvivingBeginLater _ _ later) (SurvivingBeginHere _ _ atHead openTail) =
  void (noLaterBegin actor aligned openTail (afterBeginInstalled actor action tag checked atHead) (survivingBeginOccurs later))
survivingBeginsAtSameSite (AlignedStep _ _ _ _ aligned) (SurvivingBeginLater _ _ a) (SurvivingBeginLater _ _ b) =
  cong S (survivingBeginsAtSameSite aligned a b)

||| The open Begin is unique even in an original that previously closed
||| episodes. Only the two proposed Begin suffixes must contain no Unload
||| of their own actor.
export
0 survivingBeginsUnique :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
  AlignedTransitions name key world error value ne ke tape ->
  (first, second : LocatedActionOccurrence (LBegin actor) tape) ->
  NoParentUnload actor (afterActionOccurrence first) -> NoParentUnload actor (afterActionOccurrence second) ->
  locatedActionOrdinal first = locatedActionOrdinal second
survivingBeginsUnique aligned first second noCloseA noCloseB =
  survivingBeginsAtSameSite aligned (survivingBeginLocation first noCloseA) (survivingBeginLocation second noCloseB)
