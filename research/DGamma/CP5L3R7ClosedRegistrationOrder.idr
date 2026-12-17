module DGamma.CP5L3R7ClosedRegistrationOrder

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R7ClosedRegistrationInterval
import DGamma.CP5O20RetainedClosingIndexSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Both boundaries of the recovered installation are on the physical tape,
||| strictly enclosing the exact classified Insert. The right coordinate is
||| the newly recovered FIRST close, not the classifier's arbitrary later one.
export
0 l3r7ClosedRegistrationOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq trace) ->
  {generation : RegistrationGeneration name} ->
  (closed : DeletedGenerationClassification name key world error value nameEq trace generation) ->
  (openedAt : Nat ** closedAt : Nat **
    ( LT openedAt (registrationOrdinal (deletedOccurrence closed)),
      LT (registrationOrdinal (deletedOccurrence closed)) closedAt,
      rawClosingActionAt name key world error value openedAt trace = Just (LBegin (deletedParent closed)),
      rawClosingActionAt name key world error value closedAt trace = Just (LUnload (deletedParent closed))))
l3r7ClosedRegistrationOrder {name} {key} {world} {error} {value}
  nameEq keyEq protocol trace premises closed =
    case l3r7ClosedRegistrationInterval nameEq keyEq protocol trace premises closed of
      (opener, closer) => locate (deletedOccurrence closed) opener closer
  where
    0 beforeHead : {begin, middle, end : SystemState name key value world error} ->
      (earlier : Transitions begin middle) -> (later : Transitions middle end) ->
      (index : Nat) -> LT index (transitionCount earlier) ->
      rawClosingActionAt name key world error value index (appendTransitions earlier later) =
      rawClosingActionAt name key world error value index earlier
    beforeHead NoTransitions later Z smaller = void (succNotLTEzero smaller)
    beforeHead NoTransitions later (S n) smaller = void (succNotLTEzero smaller)
    beforeHead (MoreTransitions (Fired eqN eqK action tag checked) tail) later Z smaller = Refl
    beforeHead (MoreTransitions edge tail) later (S n) smaller = beforeHead tail later n (fromLteSucc smaller)

    0 headAfter : {begin, middle, end, stop : SystemState name key value world error} ->
      (earlier : Transitions begin middle) -> (edge : Transition middle end) ->
      (later : Transitions end stop) ->
      LT (transitionCount earlier) (transitionCount (appendTransitions earlier (MoreTransitions edge later)))
    headAfter NoTransitions edge later = LTESucc LTEZero
    headAfter (MoreTransitions old tail) edge later = LTESucc (headAfter tail edge later)

    0 point : {child, parent : name} -> {component : Component key value world error} ->
      (birth : LocatedGeneratedRegistration child parent component trace) ->
      (opener : LastOpeningResult name key world error value nameEq keyEq parent (beforeRegistration birth)) ->
      (index : Nat) ->
      rawClosingActionAt name key world error value index
        (MoreTransitions (registrationTransition birth) (afterRegistration birth)) = Just (LUnload parent) ->
      (openedAt : Nat ** closedAt : Nat **
        ( LT openedAt (registrationOrdinal birth), LT (registrationOrdinal birth) closedAt,
          rawClosingActionAt name key world error value openedAt trace = Just (LBegin parent),
          rawClosingActionAt name key world error value closedAt trace = Just (LUnload parent)))
    point birth opener Z exact = case trans (sym (registrationAction birth)) (justInjective (headRead birth exact)) of
      Refl impossible
      where
        0 headRead : (occurrence : LocatedGeneratedRegistration child parent component trace) ->
          rawClosingActionAt name key world error value Z
            (MoreTransitions (registrationTransition occurrence) (afterRegistration occurrence)) = Just (LUnload parent) ->
          Just (transitionAction (registrationTransition occurrence)) = Just (LUnload parent)
        headRead (MkLocatedGeneratedRegistration _ _ _ (Fired _ _ _ _ _) _ _ _) readback = readback
    point birth opener (S n) exact =
      (transitionCount (traceBeforeLastOpening opener) ** registrationOrdinal birth + S n **
        ( openingWithin birth opener,
          replace {p = LT (registrationOrdinal birth)}
            (plusSuccRightSucc (registrationOrdinal birth) n)
            (LTESucc (lteAddRight {m = n} (registrationOrdinal birth))),
          trans (cong (rawClosingActionAt name key world error value (transitionCount (traceBeforeLastOpening opener)))
            (sym (registrationDecomposition birth)))
            (trans (beforeHead (beforeRegistration birth)
              (MoreTransitions (registrationTransition birth) (afterRegistration birth))
              (transitionCount (traceBeforeLastOpening opener)) (openingWithin birth opener))
              (trans (cong (rawClosingActionAt name key world error value (transitionCount (traceBeforeLastOpening opener)))
                (sym (openingSplit opener)))
                (rawClosingActionAtSplit name key world error value (traceBeforeLastOpening opener)
                  (beginTransition (lastOpeningStep opener)) (traceAfterLastOpening opener)))),
          trans (cong (rawClosingActionAt name key world error value (registrationOrdinal birth + S n))
            (sym (registrationDecomposition birth)))
            (trans (o20ClosingActionAtAppend name key world error value (beforeRegistration birth)
              (MoreTransitions (registrationTransition birth) (afterRegistration birth)) (S n)) exact)))
      where
        0 openingWithin : (occurrence : LocatedGeneratedRegistration child parent component trace) ->
          (beginning : LastOpeningResult name key world error value nameEq keyEq parent (beforeRegistration occurrence)) ->
          LT (transitionCount (traceBeforeLastOpening beginning)) (registrationOrdinal occurrence)
        openingWithin occurrence beginning =
          replace {p = \preceding => LT (transitionCount (traceBeforeLastOpening beginning)) (transitionCount preceding)}
            (openingSplit beginning) (headAfter (traceBeforeLastOpening beginning)
              (beginTransition (lastOpeningStep beginning)) (traceAfterLastOpening beginning))

    0 locate : {child, parent : name} -> {component : Component key value world error} ->
      (birth : LocatedGeneratedRegistration child parent component trace) ->
      LastOpeningResult name key world error value nameEq keyEq parent (beforeRegistration birth) ->
      FirstClosingResult name key world error value nameEq keyEq parent
        (MoreTransitions (registrationTransition birth) (afterRegistration birth)) ->
      (openedAt : Nat ** closedAt : Nat **
        ( LT openedAt (registrationOrdinal birth), LT (registrationOrdinal birth) closedAt,
          rawClosingActionAt name key world error value openedAt trace = Just (LBegin parent),
          rawClosingActionAt name key world error value closedAt trace = Just (LUnload parent)))
    locate birth opener closer = point birth opener (transitionCount (traceBeforeFirstClosing closer))
      (trans (cong (rawClosingActionAt name key world error value (transitionCount (traceBeforeFirstClosing closer)))
        (sym (closingSplit closer)))
        (rawClosingActionAtSplit name key world error value (traceBeforeFirstClosing closer)
          (unloadTransition (firstClosingStep closer)) (traceAfterFirstClosing closer)))
