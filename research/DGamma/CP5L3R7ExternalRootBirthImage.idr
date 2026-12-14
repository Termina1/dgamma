module DGamma.CP5L3R7ExternalRootBirthImage

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Data.Nat

%default total
%unbound_implicits off

||| External birth history DOES give a positive match even if that root later
||| runs a closing activation. Locate its true right birth, with the original
||| root name and component, and the accepted generation image. This is not
||| a retained generated-event match or a deletion/sort origin.
export
0 l3r7ExternalRootBirthImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  {mapping : RegistrationGenerationBijection name} -> {leftOffset, rightOffset : Nat} ->
  (roots : ExternalRootBirthCorrespondence mapping leftOffset left rightOffset right) ->
  (root : name) -> (component : Component key value world error) -> (site : Nat) ->
  (0 actual : rawClosingActionAt name key world error value site left = Just (OInsert root Root component)) ->
  (target : Nat **
    ( rawClosingActionAt name key world error value target right = Just (OInsert root Root component),
      generationForward mapping (MkRegistrationGeneration root (leftOffset + site)) =
        MkRegistrationGeneration root (rightOffset + target)))
l3r7ExternalRootBirthImage ExternalRootBirthCorrespondenceEnd root component site actual =
  case actual of Refl impossible
l3r7ExternalRootBirthImage {name} {key} {world} {error} {value}
  (SkipLeftNonExternalRootBirth action edge rest edgeExact ordinary later) root component Z actual =
    case trans (sym ordinary) (cong isExternalRootBirthAction (trans (sym edgeExact)
      (justInjective (trans (sym (rawClosingActionAtSplit name key world error value NoTransitions edge rest)) actual)))) of
        Refl impossible
l3r7ExternalRootBirthImage {mapping} {leftOffset}
  (SkipLeftNonExternalRootBirth action edge rest edgeExact ordinary later) root component (S site) actual =
    case l3r7ExternalRootBirthImage later root component site actual of
      (target ** (found, mapped)) => (target ** (found,
        trans (cong (\physical => generationForward mapping (MkRegistrationGeneration root physical))
          (sym (plusSuccRightSucc leftOffset site))) mapped))
l3r7ExternalRootBirthImage {rightOffset}
  (SkipRightNonExternalRootBirth action edge rest edgeExact ordinary later) root component site actual =
    case l3r7ExternalRootBirthImage later root component site actual of
      (target ** (found, mapped)) => (S target ** (found,
        trans mapped (cong (MkRegistrationGeneration root) (plusSuccRightSucc rightOffset target))))
l3r7ExternalRootBirthImage {name} {key} {world} {error} {value} {mapping} {leftOffset} {rightOffset}
  (MatchExternalRootBirth leftEdge leftRest rightEdge rightRest leftExact rightExact mapped later) root component Z actual =
    case trans (sym leftExact) (justInjective (trans (sym
      (rawClosingActionAtSplit name key world error value NoTransitions leftEdge leftRest)) actual)) of
      Refl => (Z ** (trans (rawClosingActionAtSplit name key world error value NoTransitions rightEdge rightRest) (cong Just rightExact),
        trans (cong (\physical => generationForward mapping (MkRegistrationGeneration root physical))
          (plusZeroRightNeutral leftOffset))
          (trans mapped (cong (MkRegistrationGeneration root) (sym (plusZeroRightNeutral rightOffset))))))
l3r7ExternalRootBirthImage {mapping} {leftOffset} {rightOffset}
  (MatchExternalRootBirth leftEdge leftRest rightEdge rightRest leftExact rightExact mapped later) root component (S site) actual =
    case l3r7ExternalRootBirthImage later root component site actual of
      (target ** (found, shifted)) => (S target ** (found,
        trans (cong (\physical => generationForward mapping (MkRegistrationGeneration root physical))
          (sym (plusSuccRightSucc leftOffset site)))
          (trans shifted (cong (MkRegistrationGeneration root) (plusSuccRightSucc rightOffset target)))))
