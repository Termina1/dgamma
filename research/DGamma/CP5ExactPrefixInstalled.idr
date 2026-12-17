module DGamma.CP5ExactPrefixInstalled

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ExactFinalMask
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5GuardLegalIndependent
import DGamma.CP5GuardLegalPhysical
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PartitionOwners
import DGamma.CP5L3R61PrefixPlan
import DGamma.CP5L3R65ComplementMember
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

0 memberOfSnoc : {a : Type} -> (xs : List a) -> {x, y : a} -> Elem x (xs ++ [y]) -> Either (Elem x xs) (x = y)
memberOfSnoc [] Here = Right Refl
memberOfSnoc [] (There none) = void (uninhabited none)
memberOfSnoc (_ :: _) Here = Left Here
memberOfSnoc (_ :: rest) (There later) = case memberOfSnoc rest later of
  Left at => Left (There at)
  Right end => Right end

0 readAllMember : {a : Type} -> {pred : a -> Type} -> {xs : List a} -> {x : a} -> Elem x xs -> All pred xs -> pred x
readAllMember Here (fact :: _) = fact
readAllMember (There tail) (_ :: claims) = readAllMember tail claims

0 preservesInstalledExceptUnload : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) -> (action : Action name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState) -> Not (action = LUnload actor) ->
  installedAt @{ne} actor before = True -> installedAt @{ne} actor afterState = True
preservesInstalledExceptUnload ne ke actor before afterState action tag checked noClose source =
  case installationEvolutionStep ne ke actor action tag before afterState checked of
    RemainedInstalled _ remains => remains
    RemainedUninstalled absent _ => void (uninhabited (trans (sym absent) source))
    OpenedInstallation => snd (snd (lBeginBoundary ne ke actor before afterState LBeginTag checked))
    ClosedInstallation => void (noClose Refl)

||| The physical prefix plan alone retains only currently installed letters.
||| This lets a proof recurse on the plan without re-running the scanner
||| or requiring all-origin replay capital for its intermediate prefixes.
export
0 exactPrefixLetterInstalled : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, cut, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {physical : Transitions first cut} -> {letters : List (L3R61Forward whole)} ->
  AlignedTransitions name key world error value ne ke whole -> L3R61PrefixPlan ne ke whole physical letters ->
  (letter : L3R61Forward whole) -> Elem letter letters -> installedAt @{ne} (forwardActor letter) cut = True
exactPrefixLetterInstalled _ (L3R61PrefixStart _ _ _) _ none = void (uninhabited none)
exactPrefixLetterInstalled {name} {key} {world} {error} {value} {ne} {ke} aligned
    (L3R61PrefixFrame _ _ _ {before} {afterState} {physical} edge remaining split neutral _ previous) letter at =
  case alignedAppendSplit physical (MoreTransitions edge remaining)
    (replace {p = AlignedTransitions name key world error value ne ke} (sym split) aligned) of
    (_, AlignedStep found tag checked _ _) => preservesInstalledExceptUnload ne ke (forwardActor letter) before afterState found tag checked
      (\same => reject found tag checked neutral same) (exactPrefixLetterInstalled aligned previous letter at)
  where
    0 reject : (action : Action name key value world error) -> (tag : RuleTag) ->
      (0 check : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
      l3r60NeutralCheck (Fired {before} {afterState} ne ke action tag check) = True ->
      action = LUnload (forwardActor letter) -> Void
    reject (LUnload _) tag check contra Refl = uninhabited contra
exactPrefixLetterInstalled {ne} {ke} aligned (L3R61PrefixAdvance _ _ _ {letters} advanced _ previous) letter at =
  case snd (locatedPhysicalMove aligned (forwardOccurrence advanced)) of
    CheckedGuardMove _ checked => case memberOfSnoc letters at of
      Left present => preservesInstalledExceptUnload ne ke (forwardActor letter)
        (actionBeforeState (forwardOccurrence advanced)) (actionAfterState (forwardOccurrence advanced))
        (LAdvance (forwardActor advanced)) (transitionTag (locatedTransition (forwardOccurrence advanced))) checked
        (\Refl impossible) (exactPrefixLetterInstalled aligned previous letter present)
      Right same => replace {p = \label => installedAt @{ne} (forwardActor label) (actionAfterState (forwardOccurrence advanced)) = True}
        (sym same) (preservesInstalledExceptUnload ne ke (forwardActor advanced)
        (actionBeforeState (forwardOccurrence advanced)) (actionAfterState (forwardOccurrence advanced))
        (LAdvance (forwardActor advanced)) (transitionTag (locatedTransition (forwardOccurrence advanced))) checked
        (\Refl impossible) (lAdvanceStartsInstalled ne ke (forwardActor advanced)
          (actionBeforeState (forwardOccurrence advanced)) (actionAfterState (forwardOccurrence advanced))
          (transitionTag (locatedTransition (forwardOccurrence advanced)))
          (checkedActionProjects ne ke (LAdvance (forwardActor advanced)) (actionBeforeState (forwardOccurrence advanced))
            (actionAfterState (forwardOccurrence advanced)) (transitionTag (locatedTransition (forwardOccurrence advanced))) checked)))
exactPrefixLetterInstalled aligned (L3R61PrefixClose _ _ _ closing Refl Refl partitioned _ _ previous) letter member =
  case snd (locatedPhysicalMove aligned (unloadAt closing)) of
    CheckedGuardMove _ checked => trans (sym (foreignInstalledStable (unloadNameEq closing) (unloadKeyEq closing) (forwardActor letter) (LUnload (unloadActor closing))
      (readAllMember member (snd (l3r61PartitionOwners partitioned))) (actionBeforeState (unloadAt closing)) (actionAfterState (unloadAt closing))
      (transitionTag (locatedTransition (unloadAt closing)))
      (checkedActionProjects (unloadNameEq closing) (unloadKeyEq closing) (LUnload (unloadActor closing)) (actionBeforeState (unloadAt closing)) (actionAfterState (unloadAt closing))
        (transitionTag (locatedTransition (unloadAt closing))) checked)))
      (exactPrefixLetterInstalled aligned previous letter (l3r65ComplementMember partitioned member))

0 mappedMember : {a, b : Type} -> (f : a -> b) -> (word : List a) -> {y : b} -> Elem y (map f word) ->
  (x : a ** (Elem x word, f x = y))
mappedMember f (_ :: _) Here = (_ ** (Here, Refl))
mappedMember f (_ :: rest) (There later) = case mappedMember f rest later of
  (x ** (member, exact)) => (x ** (There member, exact))

||| The suffix selector is stable on the actual prefix plan. No separate
||| prefix inventory or closure side conditions are needed at each cut.
export
0 exactPlanMaskStable : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, cut, middle, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {physical : Transitions first cut} -> {letters : List (L3R61Forward whole)} ->
  {stage : name -> Type} -> (encode : SystemState name key value world error -> gamma) ->
  (stageAt : (label : L3R61Forward whole) -> stage (forwardActor label)) ->
  AlignedTransitions name key world error value ne ke whole -> L3R61PrefixPlan ne ke whole physical letters ->
  (edge : Transition cut middle) -> (rest : Transitions middle last) ->
  (letter : ExactLetter name gamma stage) -> Elem letter (map (exactPhysicalLetter {stage} encode stageAt) letters) ->
  exactFinalMask ne (MoreTransitions edge rest) (letterOwner letter) = exactFinalMask ne rest (letterOwner letter)
exactPlanMaskStable {letters} {stage} encode stageAt aligned plan edge rest letter member =
  case mappedMember (exactPhysicalLetter {stage} encode stageAt) letters member of
    (native ** (found, Refl)) => rewrite exactPrefixLetterInstalled aligned plan native found in Refl
