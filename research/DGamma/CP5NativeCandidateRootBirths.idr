module DGamma.CP5NativeCandidateRootBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 rootBirthPair : {name, key, world, error : Type} -> {value : key -> Type} ->
  Nat -> Nat -> Action name key value world error -> List (RegistrationGeneration name, RegistrationGeneration name)
rootBirthPair left right (OInsert actor Root _) = [(MkRegistrationGeneration actor left, MkRegistrationGeneration actor right)]
rootBirthPair _ _ _ = []

||| The physical root-birth pair list is read from the exact root-input
||| correspondence. Its ordinals count all transitions, not only commands.
public export
0 candidateRootBirthPairs :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {0 startL, endL, startR, endR : SystemState name key value world error} ->
  {0 left : Transitions startL endL} -> {0 right : Transitions startR endR} ->
  Nat -> Nat -> SameExternalOrchestration ne left right ->
  List (RegistrationGeneration name, RegistrationGeneration name)
candidateRootBirthPairs lo ro SameExternalOrchestrationEnd = []
candidateRootBirthPairs lo ro (SkipLeftInternal _ _ _ rest) = candidateRootBirthPairs (S lo) ro rest
candidateRootBirthPairs lo ro (SkipRightInternal _ _ _ rest) = candidateRootBirthPairs lo (S ro) rest
candidateRootBirthPairs lo ro (MatchExternalInput action _ _ _ _ _ _ _ _ rest) =
  rootBirthPair lo ro action ++ candidateRootBirthPairs (S lo) (S ro) rest

private
0 internalNotRootBirth : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {start, end : SystemState name key value world error} -> (edge : Transition start end) ->
  Not (RootOrchestrationStep ne edge) -> isExternalRootBirthAction (transitionAction edge) = False
internalNotRootBirth edge notExternal = atAction (transitionAction edge) Refl
  where
    0 atAction : (action : Action name key value world error) -> transitionAction edge = action ->
      isExternalRootBirthAction action = False
    atAction (OInsert _ Root _) exact = void (notExternal (RootInsertStep exact))
    atAction (OInsert _ (ChildOf _) _) _ = Refl
    atAction (ORetire _) _ = Refl
    atAction (ORemove _) _ = Refl
    atAction (LBegin _) _ = Refl
    atAction (LAdvance _) _ = Refl
    atAction (LDivert _) _ = Refl
    atAction (LLeave _) _ = Refl
    atAction (LUnload _) _ = Refl

||| Equations only on the finite physical root-birth rows suffice for the
||| historical root correspondence; unrelated root lifetimes cannot be used
||| to reassign child subtrees (Thm. 73 proof, lines 2359–2363).
export
0 candidateRootBirthsCoupled :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {startL, endL, startR, endR : SystemState name key value world error} ->
  {left : Transitions startL endL} -> {right : Transitions startR endR} ->
  (lo, ro : Nat) -> (roots : SameExternalOrchestration ne left right) ->
  (mapping : RegistrationGenerationBijection name) ->
  (0 pairs : (a, b : RegistrationGeneration name) -> Elem (a, b) (candidateRootBirthPairs lo ro roots) ->
    generationForward mapping a = b) -> ExternalRootBirthCorrespondence mapping lo left ro right
candidateRootBirthsCoupled lo ro SameExternalOrchestrationEnd mapping pairs = ExternalRootBirthCorrespondenceEnd
candidateRootBirthsCoupled lo ro (SkipLeftInternal edge rest internal matched) mapping pairs =
  SkipLeftNonExternalRootBirth (transitionAction edge) edge rest Refl (internalNotRootBirth edge internal)
    (candidateRootBirthsCoupled (S lo) ro matched mapping pairs)
candidateRootBirthsCoupled {left = NoTransitions} lo ro (SkipRightInternal edge rest internal matched) mapping pairs =
  SkipRightNonExternalRootBirth (transitionAction edge) edge rest Refl (internalNotRootBirth edge internal)
    (candidateRootBirthsCoupled lo (S ro) matched mapping pairs)
candidateRootBirthsCoupled {left = MoreTransitions _ _} lo ro (SkipRightInternal edge rest internal matched) mapping pairs =
  SkipRightNonExternalRootBirth (transitionAction edge) edge rest Refl (internalNotRootBirth edge internal)
    (candidateRootBirthsCoupled lo (S ro) matched mapping pairs)
candidateRootBirthsCoupled lo ro (MatchExternalInput (OInsert actor Root comp) le ls _ re rs _ el er rest) mapping pairs =
  MatchExternalRootBirth le ls re rs el er (pairs _ _ Here)
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping (\a, b, found => pairs a b (There found)))
candidateRootBirthsCoupled lo ro (MatchExternalInput (OInsert actor (ChildOf parent) comp) le ls _ re rs _ el er rest) mapping pairs =
  SkipLeftNonExternalRootBirth _ le ls el Refl (SkipRightNonExternalRootBirth _ re rs er Refl
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping pairs))
candidateRootBirthsCoupled lo ro (MatchExternalInput (ORetire actor) le ls _ re rs _ el er rest) mapping pairs =
  SkipLeftNonExternalRootBirth _ le ls el Refl (SkipRightNonExternalRootBirth _ re rs er Refl
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping pairs))
candidateRootBirthsCoupled lo ro (MatchExternalInput (ORemove actor) le ls _ re rs _ el er rest) mapping pairs =
  SkipLeftNonExternalRootBirth _ le ls el Refl (SkipRightNonExternalRootBirth _ re rs er Refl
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping pairs))
candidateRootBirthsCoupled lo ro (MatchExternalInput (LBegin actor) le ls _ re rs _ el er rest) mapping pairs =
  SkipLeftNonExternalRootBirth _ le ls el Refl (SkipRightNonExternalRootBirth _ re rs er Refl
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping pairs))
candidateRootBirthsCoupled lo ro (MatchExternalInput (LAdvance actor) le ls _ re rs _ el er rest) mapping pairs =
  SkipLeftNonExternalRootBirth _ le ls el Refl (SkipRightNonExternalRootBirth _ re rs er Refl
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping pairs))
candidateRootBirthsCoupled lo ro (MatchExternalInput (LDivert actor) le ls _ re rs _ el er rest) mapping pairs =
  SkipLeftNonExternalRootBirth _ le ls el Refl (SkipRightNonExternalRootBirth _ re rs er Refl
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping pairs))
candidateRootBirthsCoupled lo ro (MatchExternalInput (LLeave actor) le ls _ re rs _ el er rest) mapping pairs =
  SkipLeftNonExternalRootBirth _ le ls el Refl (SkipRightNonExternalRootBirth _ re rs er Refl
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping pairs))
candidateRootBirthsCoupled lo ro (MatchExternalInput (LUnload actor) le ls _ re rs _ el er rest) mapping pairs =
  SkipLeftNonExternalRootBirth _ le ls el Refl (SkipRightNonExternalRootBirth _ re rs er Refl
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping pairs))
