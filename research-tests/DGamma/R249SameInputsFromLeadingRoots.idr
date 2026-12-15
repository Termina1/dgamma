module DGamma.R249SameInputsFromLeadingRoots

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R249ScanGenerationStableTails
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Genuine CP3 same inputs for two actual leading root births followed by
||| native suffixes without insert/remove. The actual external relation is
||| retained; the tails scan different activation histories independently.
public export
0 r249SameInputsFromLeadingRoots :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  (left : Transitions leftFirst leftEnd) -> (right : Transitions rightFirst rightEnd) ->
  (root0, root1 : name) -> (component0, component1 : Component key value world error) ->
  rawClosingActionAt name key world error value 0 left = Just (OInsert root0 Root component0) ->
  rawClosingActionAt name key world error value 1 left = Just (OInsert root1 Root component1) ->
  rawClosingActionAt name key world error value 0 right = Just (OInsert root0 Root component0) ->
  rawClosingActionAt name key world error value 1 right = Just (OInsert root1 Root component1) ->
  SameExternalOrchestration nameEq left right ->
  ((offset : Nat) -> (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
    rawClosingActionAt name key world error value (S (S offset)) left = Just (OInsert actor parent component) -> Void) ->
  ((offset : Nat) -> (actor : name) -> rawClosingActionAt name key world error value (S (S offset)) left = Just (ORemove actor) -> Void) ->
  ((offset : Nat) -> (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
    rawClosingActionAt name key world error value (S (S offset)) right = Just (OInsert actor parent component) -> Void) ->
  ((offset : Nat) -> (actor : name) -> rawClosingActionAt name key world error value (S (S offset)) right = Just (ORemove actor) -> Void) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right **
    (generatedGenerationBijection inputs = identityRegistrationGenerationBijection,
     currentNameBijection (endpointRenaming inputs) = identityNameBijection))
r249SameInputsFromLeadingRoots nameEq keyEq NoTransitions right r0 r1 c0 c1 l0 l1 p0 p1 external leftInsert leftRemove rightInsert rightRemove = case l0 of Refl impossible
r249SameInputsFromLeadingRoots nameEq keyEq (MoreTransitions edge NoTransitions) right r0 r1 c0 c1 l0 l1 p0 p1 external leftInsert leftRemove rightInsert rightRemove = case l1 of Refl impossible
r249SameInputsFromLeadingRoots nameEq keyEq (MoreTransitions edge (MoreTransitions successor rest)) NoTransitions r0 r1 c0 c1 l0 l1 p0 p1 external leftInsert leftRemove rightInsert rightRemove = case p0 of Refl impossible
r249SameInputsFromLeadingRoots nameEq keyEq (MoreTransitions edge (MoreTransitions successor rest)) (MoreTransitions other NoTransitions) r0 r1 c0 c1 l0 l1 p0 p1 external leftInsert leftRemove rightInsert rightRemove = case p1 of Refl impossible
r249SameInputsFromLeadingRoots {name} {key} {world} {error} {value} nameEq keyEq
    (MoreTransitions leftHead0 (MoreTransitions leftHead1 leftTail))
    (MoreTransitions rightHead0 (MoreTransitions rightHead1 rightTail))
    root0 root1 component0 component1 left0 left1 right0 right1 external leftInsert leftRemove rightInsert rightRemove =
  case r249ScanGenerationStableTails nameEq leftTail rightTail 2 2
    (advanceRegistrationIndex @{nameEq} 1 (OInsert root1 Root component1)
      (advanceRegistrationIndex @{nameEq} 0 (OInsert root0 Root component0) emptyRegistrationIndex))
    (advanceRegistrationIndex @{nameEq} 1 (OInsert root1 Root component1)
      (advanceRegistrationIndex @{nameEq} 0 (OInsert root0 Root component0) emptyRegistrationIndex)) leftInsert leftRemove rightInsert rightRemove of
    (leftResult ** rightResult ** (tree, leftLive, rightLive, roots)) =>
      (MkSameOrchestrationModuloGenerated identityRegistrationGenerationBijection
        external
        (MatchExternalRootBirth _ _ _ _ (headRead leftHead0 _ _ left0) (headRead rightHead0 _ _ right0) Refl
          (MatchExternalRootBirth _ _ _ _ (headRead leftHead1 _ _ left1) (headRead rightHead1 _ _ right1) Refl roots))
        (MkRegistrationCorrespondenceByGeneration leftResult rightResult
          (SkipLeftNonRegistration (OInsert root0 Root component0) _ _ (headRead leftHead0 _ _ left0) Refl
            (SkipLeftNonRegistration (OInsert root1 Root component1) _ _ (headRead leftHead1 _ _ left1) Refl
              (SkipRightNonRegistration (OInsert root0 Root component0) _ _ (headRead rightHead0 _ _ right0) Refl
                (SkipRightNonRegistration (OInsert root1 Root component1) _ _ (headRead rightHead1 _ _ right1) Refl tree)))))
        (MkCurrentEndpointRenaming identityNameBijection
          (\selected, row, found, root => Refl) (\selected, row, found, root => Refl)
          (\selected, stamp, found => Right (stamp ** (Refl, trans
            (cong (lookupCurrentGeneration @{nameEq} selected) (trans rightLive (sym leftLive))) found)))
          (\selected, stamp, found => Right (stamp ** (Refl, trans
            (cong (lookupCurrentGeneration @{nameEq} selected) (trans leftLive (sym rightLive))) found))))
       ** (Refl, Refl))
  where
    0 headRead : {before, middle, final : SystemState name key value world error} ->
      (edge : Transition before middle) -> (rest : Transitions middle final) ->
      (action : Action name key value world error) ->
      rawClosingActionAt name key world error value Z (MoreTransitions edge rest) = Just action ->
      transitionAction edge = action
    headRead (Fired ne ke request tag checked) rest action read = justInjective read
