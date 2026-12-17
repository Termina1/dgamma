module DGamma.R282ContinuationCutCriterion

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5UniqueRawNameOrdinalCapital
import DGamma.R281ReachedOASuccess
import DGamma.R282SealedHop

%default total
%unbound_implicits off

||| On the exact returned tape, once the new left image is linked back to
||| the crossed control, the next contact is equivalent to the new right
||| image pulling back to the immediate post-pair suffix cell. This leaves
||| the requested-origin links and native causal guards separate.
public export
0 r282ContinuationCutCriterion :
  {name, key, world, error, result : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {leftRequest, rightRequest, nextLeftRequest, nextRightRequest : Action name key value world error} ->
  {left : LocatedActionOccurrence leftRequest (cursorTrace prior)} ->
  {right : LocatedActionOccurrence rightRequest (cursorTrace prior)} ->
  (step : R281ReachedOASuccess prior left right rightOwner) ->
  (nextLeft : LocatedActionOccurrence nextLeftRequest (cursorTrace (nextCursor step))) ->
  (nextRight : LocatedActionOccurrence nextRightRequest (cursorTrace (nextCursor step))) ->
  (consume : (hop : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (cursorTrace prior) (cursorTrace (nextCursor step))) ->
    (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence hop) nextLeft) = locatedActionOrdinal left ->
      (locatedActionOrdinal nextLeft = S (locatedActionOrdinal left),
       (S (locatedActionOrdinal nextLeft) = locatedActionOrdinal nextRight ->
         locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence hop) nextRight) = S (S (locatedActionOrdinal left))),
       (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence hop) nextRight) = S (S (locatedActionOrdinal left)) ->
         S (locatedActionOrdinal nextLeft) = locatedActionOrdinal nextRight))) -> result) -> result
r282ContinuationCutCriterion {left} step nextLeft nextRight consume =
  case r282SealedHop step of
    (hop ** (_, _, relation)) => consume hop (\sameLeft =>
      finish (relation nextLeft) (relation nextRight) sameLeft)
  where
    0 finish : {leftPull, rightPull : Nat} ->
      AdjacentSwapOrdinalRelation (locatedActionOrdinal left) (locatedActionOrdinal nextLeft) leftPull ->
      AdjacentSwapOrdinalRelation (locatedActionOrdinal left) (locatedActionOrdinal nextRight) rightPull ->
      leftPull = locatedActionOrdinal left ->
      (locatedActionOrdinal nextLeft = S (locatedActionOrdinal left),
       (S (locatedActionOrdinal nextLeft) = locatedActionOrdinal nextRight -> rightPull = S (S (locatedActionOrdinal left))),
       (rightPull = S (S (locatedActionOrdinal left)) -> S (locatedActionOrdinal nextLeft) = locatedActionOrdinal nextRight))
    finish leftMove rightMove sameLeft =
      compareRight (uniqueAdjacentOrdinalInjective (locatedActionOrdinal left) (locatedActionOrdinal nextLeft) _ _ _
        leftMove AdjacentMovedLeftOrdinal sameLeft)
      where
        0 compareRight : (leftAt : locatedActionOrdinal nextLeft = S (locatedActionOrdinal left)) ->
          (locatedActionOrdinal nextLeft = S (locatedActionOrdinal left),
           (S (locatedActionOrdinal nextLeft) = locatedActionOrdinal nextRight -> rightPull = S (S (locatedActionOrdinal left))),
           (rightPull = S (S (locatedActionOrdinal left)) -> S (locatedActionOrdinal nextLeft) = locatedActionOrdinal nextRight))
        compareRight leftAt = (leftAt,
          \contact => trans (o19AdjacentSourceOrdinalExact (locatedActionOrdinal left) (locatedActionOrdinal nextRight) rightPull rightMove)
            (trans (cong (\at => DPair.fst (adjacentSwapOrdinalExhaustive (locatedActionOrdinal left) at))
               (trans (sym contact) (cong S leftAt)))
              (sym (o19AdjacentSourceOrdinalExact (locatedActionOrdinal left) (S (S (locatedActionOrdinal left)))
                (S (S (locatedActionOrdinal left))) (AdjacentSuffixOrdinal reflexive)))),
          \sameRight => trans (cong S leftAt) (sym (uniqueAdjacentOrdinalInjective (locatedActionOrdinal left)
            (locatedActionOrdinal nextRight) _ _ _ rightMove (AdjacentSuffixOrdinal reflexive) sameRight)))
