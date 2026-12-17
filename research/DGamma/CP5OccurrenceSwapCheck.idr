module DGamma.CP5OccurrenceSwapCheck

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5OccurrenceSwapDiamond
import DGamma.CP5OccurrenceSwapExternal
import DGamma.CP5OccurrenceSwapGuard
import DGamma.CP5OccurrenceSwapReplay
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

private
childParent : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> Maybe name
childParent (OInsert _ (ChildOf parent) _) = Just parent
childParent _ = Nothing

private
record BirthAction {name, key, world, error : Type} {value : key -> Type}
  (action : Action name key value world error) where
  constructor MkBirthAction
  childName : name
  parentName : name
  childComponent : Component key value world error
  0 exactBirth : action = OInsert childName (ChildOf parentName) childComponent

private
0 noBirthParent : {name, key, world, error : Type} -> {value : key -> Type} ->
  {action : Action name key value world error} -> childParent action = Nothing -> Not (BirthAction action)
noBirthParent absent (MkBirthAction child parent component birth) =
  absurd (trans (sym absent) (cong childParent birth))

private
0 inspectBirthAction : {name, key, world, error : Type} -> {value : key -> Type} ->
  (action : Action name key value world error) -> Dec (BirthAction action)
inspectBirthAction (OInsert child (ChildOf parent) component) = Yes (MkBirthAction child parent component Refl)
inspectBirthAction (OInsert _ Root _) = No (noBirthParent Refl)
inspectBirthAction (ORetire _) = No (noBirthParent Refl)
inspectBirthAction (ORemove _) = No (noBirthParent Refl)
inspectBirthAction (LBegin _) = No (noBirthParent Refl)
inspectBirthAction (LAdvance _) = No (noBirthParent Refl)
inspectBirthAction (LDivert _) = No (noBirthParent Refl)
inspectBirthAction (LLeave _) = No (noBirthParent Refl)
inspectBirthAction (LUnload _) = No (noBirthParent Refl)

private
0 checkLicenseAway :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (action : Action name key value world error) -> (other : name) ->
  Dec (OccurrenceLicenseAway action other)
checkLicenseAway nameEq action other = checkBirth (inspectBirthAction action)
  where
    0 checkBirth : Dec (BirthAction action) -> Dec (OccurrenceLicenseAway action other)
    checkBirth (No rejected) = Yes (\child, parent, component, exact => void
      (rejected (MkBirthAction child parent component exact)))
    checkBirth (Yes (MkBirthAction child parent component birth)) =
      case decEq @{nameEq} other parent of
        Yes same => No (\safe => safe child parent component birth same)
        No different => Yes (\otherChild, otherParent, otherComponent, otherBirth, equal => different
          (trans equal (justInjective (cong childParent (trans (sym otherBirth) birth)))))

private
0 checkOrchestrationLicenses :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {first, middle, last : SystemState name key value world error} ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  (leftOrch : PaperOrchestrationStep left) -> (rightOrch : PaperOrchestrationStep right) ->
  Dec (OccurrenceLicensing (AdjacentOrchestrationOrchestration left right leftOrch rightOrch))
checkOrchestrationLicenses nameEq left right leftOrch rightOrch =
  births (inspectBirthAction (transitionAction left)) (inspectBirthAction (transitionAction right))
  where
    0 births : Dec (BirthAction (transitionAction left)) -> Dec (BirthAction (transitionAction right)) ->
      Dec (OccurrenceLicensing (AdjacentOrchestrationOrchestration left right leftOrch rightOrch))
    births (No absent) _ = Yes (\lc, lp, rc, rp, lComp, rComp, lExact, rExact => void (absent (MkBirthAction lc lp lComp lExact)))
    births _ (No absent) = Yes (\lc, lp, rc, rp, lComp, rComp, lExact, rExact => void (absent (MkBirthAction rc rp rComp rExact)))
    births (Yes (MkBirthAction lc lp lComp lExact)) (Yes (MkBirthAction rc rp rComp rExact)) =
      case (decEq @{nameEq} lc rp, decEq @{nameEq} rc lp) of
        (Yes same, _) => No (\safe => fst (safe lc lp rc rp lComp rComp lExact rExact) same)
        (_, Yes same) => No (\safe => snd (safe lc lp rc rp lComp rComp lExact rExact) same)
        (No leftDiff, No rightDiff) => Yes (\lc2, lp2, rc2, rp2, _, _, lSeen, rSeen =>
          (\same => leftDiff (trans (cong actionOwner (trans (sym lExact) lSeen))
            (trans same (justInjective (cong childParent (trans (sym rSeen) rExact))))),
           \same => rightDiff (trans (cong actionOwner (trans (sym rExact) rSeen))
            (trans same (justInjective (cong childParent (trans (sym lSeen) lExact)))))))

||| Decide the applicable native licensing obligation from the two actual
||| actions. A refusal here is a failed licensing side condition, not a
||| claim that every weaker notion of swap is impossible.
export
0 decideOccurrenceLicensing :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {first, middle, last : SystemState name key value world error} ->
  {left : Transition first middle} -> {right : Transition middle last} ->
  (orientation : AdjacentSwapOrientationEvidence left right) -> Dec (OccurrenceLicensing orientation)
decideOccurrenceLicensing nameEq (AdjacentActivationActivation left right _ _) = Yes ()
decideOccurrenceLicensing nameEq (AdjacentActivationOrchestration left right _ _) =
  checkLicenseAway nameEq (transitionAction right) (actionOwner (transitionAction left))
decideOccurrenceLicensing nameEq (AdjacentOrchestrationActivation left right _ _) =
  checkLicenseAway nameEq (transitionAction left) (actionOwner (transitionAction right))
decideOccurrenceLicensing nameEq (AdjacentOrchestrationOrchestration left right leftOrch rightOrch) =
  checkOrchestrationLicenses nameEq left right leftOrch rightOrch

||| A refusal is tied to the actual reached pair. In particular a failed
||| guard is stronger than "the search did not happen to return a replay".
||| OutsideLemma71 is a domain restriction, not a reason to claim that
||| a better-ranked interleaving is semantically forced.
public export
data OccurrenceSwapFailure :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, middle, last : SystemState name key value world error} ->
  Transition first middle -> Transition middle last -> Type where
  OutsideLemma71 :
    {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {first, middle, last : SystemState name key value world error} ->
    {left : Transition first middle} -> {right : Transition middle last} ->
    (0 classification : canonicalWorkInspectOrientation name key world error value left right = Nothing) ->
    OccurrenceSwapFailure nameEq keyEq left right
  SameOccurrenceOwner :
    {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {first, middle, last : SystemState name key value world error} ->
    {left : Transition first middle} -> {right : Transition middle last} ->
    (0 same : actionOwner (transitionAction left) = actionOwner (transitionAction right)) ->
    OccurrenceSwapFailure nameEq keyEq left right
  BothExternalInputs :
    {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {first, middle, last : SystemState name key value world error} ->
    {left : Transition first middle} -> {right : Transition middle last} ->
    (0 leftRoot : RootOrchestrationStep nameEq left) -> (0 rightRoot : RootOrchestrationStep nameEq right) ->
    OccurrenceSwapFailure nameEq keyEq left right
  CrossesRegistrationLicense :
    {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {first, middle, last : SystemState name key value world error} ->
    {left : Transition first middle} -> {right : Transition middle last} ->
    (0 orientation : AdjacentSwapOrientationEvidence left right) -> (0 conflict : Not (OccurrenceLicensing orientation)) ->
    OccurrenceSwapFailure nameEq keyEq left right
  OccurrenceEarlyBlocked :
    {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {first, middle, last : SystemState name key value world error} ->
    {left : Transition first middle} -> {right : Transition middle last} ->
    (0 refuses : Not (CheckedEarlyApplication name key world error value nameEq keyEq first
      (transitionAction right) (transitionTag right))) ->
    OccurrenceSwapFailure nameEq keyEq left right

||| Check a requested crossing, rather than choosing an interleaving from
||| the source trace. The caller's scheduling policy is not an input here.
export
0 checkNativeOccurrenceSwap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, first, middle, last, finalState : SystemState name key value world error} ->
  (source : Transitions initial finalState) -> (earlier : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) -> (later : Transitions last finalState) ->
  (decomposition : appendTransitions earlier (MoreTransitions left (MoreTransitions right later)) = source) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  Either (OccurrenceSwapFailure nameEq keyEq left right)
    (AdjacentSwapOrientationEvidence left right,
     (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right **
       AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right later diamond))
checkNativeOccurrenceSwap nameEq keyEq protocol {first} source earlier left right later decomposition bundle =
  inspect (canonicalWorkInspectOrientation name key world error value left right) Refl
  where
    0 inspect : (seen : Maybe (AdjacentSwapOrientationEvidence left right)) ->
      canonicalWorkInspectOrientation name key world error value left right = seen ->
      Either (OccurrenceSwapFailure nameEq keyEq left right)
        (AdjacentSwapOrientationEvidence left right,
         (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right **
           AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right later diamond))
    inspect Nothing unclassified = Left (OutsideLemma71 unclassified)
    inspect (Just orientation) _ = case decEq @{nameEq} (actionOwner (transitionAction left)) (actionOwner (transitionAction right)) of
      Yes same => Left (SameOccurrenceOwner same)
      No distinct => case inspectOccurrenceInputOrder nameEq left right of
        Left (leftRoot, rightRoot) => Left (BothExternalInputs leftRoot rightRoot)
        Right inputOrder => case decideOccurrenceLicensing nameEq orientation of
          No conflict => Left (CrossesRegistrationLicense orientation conflict)
          Yes safe => case decideOccurrenceEarly nameEq keyEq first (transitionAction right) (transitionTag right) of
            No refuses => Left (OccurrenceEarlyBlocked refuses)
            Yes early => Right (orientation, nativeOccurrenceReplay nameEq keyEq protocol source earlier left right later decomposition
              bundle orientation safe inputOrder distinct early)
