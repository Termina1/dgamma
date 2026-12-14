module DGamma.CP5L3R7ClosedOnlyRegistrationTree

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Construct the actual accepted asynchronous tree when every generated
||| birth belongs to a closing activation. All locations, live activations,
||| Unloads and final indexes are read from the two input tapes. Nothing is
||| returned if a generated birth cannot authentically take the discard arm.
public export
0 l3r7ClosedOnlyRegistrationTree :
  (nameEq : DecEq Nat) -> (mapping : RegistrationGenerationBijection Nat) ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState Nat Void (const Unit) Unit Void} ->
  (left : Transitions leftFirst leftEnd) -> (right : Transitions rightFirst rightEnd) ->
  Maybe (RegistrationCorrespondenceByGeneration nameEq mapping left right)
l3r7ClosedOnlyRegistrationTree nameEq mapping {leftEnd} {rightEnd} left right =
  case scanLeft Z emptyRegistrationIndex left of
    Nothing => Nothing
    Just (leftIndex ** rightIndex ** scan) => Just (MkRegistrationCorrespondenceByGeneration leftIndex rightIndex scan)
  where
    State : Type
    State = SystemState Nat Void (const Unit) Unit Void

    Op : Type
    Op = Action Nat Void (const Unit) Unit Void

    0 unload : {a, b : State} -> (parent : Nat) -> (tape : Transitions a b) ->
      Maybe (ActionOccurs (LUnload parent) tape)
    unload parent NoTransitions = Nothing
    unload parent (MoreTransitions edge rest) =
      atHead (transitionAction edge) Refl
      where
        0 atHead : (op : Op) -> transitionAction edge = op ->
          Maybe (ActionOccurs (LUnload parent) (MoreTransitions edge rest))
        atHead (LUnload owner) exact = case decEq @{nameEq} owner parent of
          Yes same => Just (ActionOccursHere edge rest (trans exact (cong LUnload same)))
          No _ => map (ActionOccursLater edge rest) (unload parent rest)
        atHead _ _ = map (ActionOccursLater edge rest) (unload parent rest)

    Classification : {a, b : State} -> Nat -> RegistrationIndexState Nat -> Op -> Transitions a b -> Type
    Classification ordinal index action later = Either (isGeneratedRegistrationAction action = False)
      (child : Nat ** parent : Nat ** component : Component Void (const Unit) Unit Void **
        (action = OInsert child (ChildOf parent) component,
         DeletedClosingRegistration (registrationEventAt @{nameEq} ordinal index child parent component) later))

    0 classify : {a, b : State} ->
      (ordinal : Nat) -> (index : RegistrationIndexState Nat) ->
      (action : Op) -> (later : Transitions a b) -> Maybe (Classification ordinal index action later)
    classify ordinal index (OInsert root Root component) later = Just (Left Refl)
    classify ordinal index (ORetire owner) later = Just (Left Refl)
    classify ordinal index (ORemove owner) later = Just (Left Refl)
    classify ordinal index (LBegin owner) later = Just (Left Refl)
    classify ordinal index (LAdvance owner) later = Just (Left Refl)
    classify ordinal index (LDivert owner) later = Just (Left Refl)
    classify ordinal index (LLeave owner) later = Just (Left Refl)
    classify ordinal index (LUnload owner) later = Just (Left Refl)
    classify ordinal (MkRegistrationIndexState live activations counts deleted) (OInsert child (ChildOf parent) component) later =
      observedActivation (eventParentActivation (registrationEventAt @{nameEq} ordinal (MkRegistrationIndexState live activations counts deleted) child parent component)) Refl
      where
        0 observedActivation : (observed : Maybe (RegistrationActivation Nat)) ->
          eventParentActivation (registrationEventAt @{nameEq} ordinal (MkRegistrationIndexState live activations counts deleted) child parent component) = observed ->
          Maybe (Classification ordinal (MkRegistrationIndexState live activations counts deleted) (OInsert child (ChildOf parent) component) later)
        observedActivation Nothing found = Nothing
        observedActivation (Just activation) found = case unload parent later of
          Nothing => Nothing
          Just closes => Just (Right (child ** parent ** component ** (Refl, MkDeletedClosingRegistration activation found closes)))

    0 scanRight : {start : State} ->
      (leftOrdinal : Nat) -> (leftIndex : RegistrationIndexState Nat) ->
      (ordinal : Nat) -> (index : RegistrationIndexState Nat) ->
      (remaining : Transitions start rightEnd) ->
      Maybe (finalIndex : RegistrationIndexState Nat **
        RegistrationTraceCorrespondence nameEq mapping leftOrdinal leftIndex
          (the (Transitions leftEnd leftEnd) NoTransitions) leftIndex ordinal index remaining finalIndex [] [])
    scanRight leftOrdinal leftIndex ordinal index NoTransitions = Just (index ** RegistrationCorrespondenceEnd)
    scanRight leftOrdinal leftIndex ordinal index (MoreTransitions edge rest) =
      case classify ordinal index (transitionAction edge) rest of
        Nothing => Nothing
        Just (Left ordinary) => case scanRight leftOrdinal leftIndex (S ordinal)
          (advanceRegistrationIndex @{nameEq} ordinal (transitionAction edge) index) rest of
            Nothing => Nothing
            Just (finalIndex ** scanned) => Just (finalIndex **
              SkipRightNonRegistration (transitionAction edge) edge rest Refl ordinary scanned)
        Just (Right (child ** parent ** component ** (shape, discard))) =>
          case scanRight leftOrdinal leftIndex (S ordinal)
            (advanceDeletedRegistrationIndex @{nameEq} ordinal child parent component index) rest of
              Nothing => Nothing
              Just (finalIndex ** scanned) => Just (finalIndex ** DiscardRightDeletedRegistration edge rest shape discard scanned)

    0 scanLeft : {start : State} -> (ordinal : Nat) -> (index : RegistrationIndexState Nat) ->
      (remaining : Transitions start leftEnd) ->
      Maybe (leftIndex : RegistrationIndexState Nat ** rightIndex : RegistrationIndexState Nat **
        RegistrationTraceCorrespondence nameEq mapping ordinal index remaining leftIndex Z emptyRegistrationIndex right rightIndex [] [])
    scanLeft ordinal index NoTransitions = case scanRight ordinal index Z emptyRegistrationIndex right of
      Nothing => Nothing
      Just (rightIndex ** scanned) => Just (index ** rightIndex ** scanned)
    scanLeft ordinal index (MoreTransitions edge rest) =
      case classify ordinal index (transitionAction edge) rest of
        Nothing => Nothing
        Just (Left ordinary) => case scanLeft (S ordinal)
          (advanceRegistrationIndex @{nameEq} ordinal (transitionAction edge) index) rest of
            Nothing => Nothing
            Just (leftIndex ** rightIndex ** scanned) => Just (leftIndex ** rightIndex **
              SkipLeftNonRegistration (transitionAction edge) edge rest Refl ordinary scanned)
        Just (Right (child ** parent ** component ** (shape, discard))) =>
          case scanLeft (S ordinal) (advanceDeletedRegistrationIndex @{nameEq} ordinal child parent component index) rest of
            Nothing => Nothing
            Just (leftIndex ** rightIndex ** scanned) => Just (leftIndex ** rightIndex ** DiscardLeftDeletedRegistration edge rest shape discard scanned)
