module DGamma.R282NextContactAfterSeal

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5UniqueRawNameOrdinalCapital
import DGamma.R246TypedForwardReadback
import DGamma.R281ReachedOASuccess
import DGamma.R282SealedHop

%default total
%unbound_implicits off

||| If a real occurrence is immediately after the crossed activation,
||| the sealed hop places the same left origin immediately before that
||| next occurrence. This guarantees contact on those images, not that
||| a supplied next request selects them or that their causal guards pass.
public export
0 r282NextContactAfterSeal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {leftRequest, rightRequest, followingRequest : Action name key value world error} ->
  {left : LocatedActionOccurrence leftRequest (cursorTrace prior)} ->
  {right : LocatedActionOccurrence rightRequest (cursorTrace prior)} ->
  (step : R281ReachedOASuccess prior left right rightOwner) ->
  (following : LocatedActionOccurrence followingRequest (cursorTrace prior)) ->
  (0 consecutive : S (locatedActionOrdinal right) = locatedActionOrdinal following) ->
  (hop : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (cursorTrace prior) (cursorTrace (nextCursor step)) **
   moved : LocatedActionOccurrence leftRequest (cursorTrace (nextCursor step)) **
   nextRight : LocatedActionOccurrence followingRequest (cursorTrace (nextCursor step)) **
     (locatedActionOrdinal moved = S (locatedActionOrdinal left),
      locatedActionOrdinal nextRight = S (S (locatedActionOrdinal left)),
      S (locatedActionOrdinal moved) = locatedActionOrdinal nextRight,
      locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence hop) moved) = locatedActionOrdinal left,
      locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence hop) nextRight) = locatedActionOrdinal following,
      transitionTag (locatedTransition nextRight) = transitionTag (locatedTransition following)))
r282NextContactAfterSeal {left} {right} step following consecutive =
  case r282SealedHop step of
    (hop ** (_, _, relation)) => case r246TypedForwardReadback hop left of
      (moved ** (leftOrigin, _, _)) => case r246TypedForwardReadback hop following of
        (nextRight ** (rightOrigin, tag, _)) =>
          exact hop moved nextRight leftOrigin rightOrigin tag
            (uniqueAdjacentOrdinalInjective (locatedActionOrdinal left) (locatedActionOrdinal moved) _ _ _
              (relation moved) AdjacentMovedLeftOrdinal leftOrigin)
            (uniqueAdjacentOrdinalInjective (locatedActionOrdinal left) (locatedActionOrdinal nextRight) _ _ _
              (relation nextRight) (AdjacentSuffixOrdinal reflexive)
              (trans rightOrigin (sym (trans (cong S (reachedWidth step)) consecutive))))
  where
    0 exact : (hop : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (cursorTrace prior) (cursorTrace (nextCursor step))) ->
      (moved : LocatedActionOccurrence leftRequest (cursorTrace (nextCursor step))) ->
      (nextRight : LocatedActionOccurrence followingRequest (cursorTrace (nextCursor step))) ->
      locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence hop) moved) = locatedActionOrdinal left ->
      locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence hop) nextRight) = locatedActionOrdinal following ->
      transitionTag (locatedTransition nextRight) = transitionTag (locatedTransition following) ->
      locatedActionOrdinal moved = S (locatedActionOrdinal left) ->
      locatedActionOrdinal nextRight = S (S (locatedActionOrdinal left)) ->
      (sameHop : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (cursorTrace prior) (cursorTrace (nextCursor step)) **
       sameMoved : LocatedActionOccurrence leftRequest (cursorTrace (nextCursor step)) **
       sameRight : LocatedActionOccurrence followingRequest (cursorTrace (nextCursor step)) **
         (locatedActionOrdinal sameMoved = S (locatedActionOrdinal left),
          locatedActionOrdinal sameRight = S (S (locatedActionOrdinal left)),
          S (locatedActionOrdinal sameMoved) = locatedActionOrdinal sameRight,
          locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence sameHop) sameMoved) = locatedActionOrdinal left,
          locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence sameHop) sameRight) = locatedActionOrdinal following,
          transitionTag (locatedTransition sameRight) = transitionTag (locatedTransition following)))
    exact hop moved nextRight leftOrigin rightOrigin tag movedAt rightAt =
      (hop ** moved ** nextRight ** (movedAt, rightAt, trans (cong S movedAt) (sym rightAt), leftOrigin, rightOrigin, tag))
