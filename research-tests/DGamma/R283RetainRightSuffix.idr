module DGamma.R283RetainRightSuffix

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5UniqueRawNameOrdinalCapital
import DGamma.R246TypedForwardReadback
import DGamma.R281ReachedOASuccess
import DGamma.R282SealedHop

import DGamma.R239PhysicalTail
import DGamma.R259PhysicalWord

%default total
%unbound_implicits off

||| Map a genuinely measured suffix of the reached tape through the one
||| sealed O/A hop. Every suffix occurrence keeps its ordinal, typed action
||| and native tag, including repeated activation labels.
public export
0 r283RetainRightSuffix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {leftRequest, rightRequest : Action name key value world error} ->
  {left : LocatedActionOccurrence leftRequest (cursorTrace prior)} ->
  {right : LocatedActionOccurrence rightRequest (cursorTrace prior)} ->
  (step : R281ReachedOASuccess prior left right rightOwner) ->
  {at : Nat} -> {word : List (Action name key value world error, RuleTag)} ->
  (0 beyond : LTE (S (S (locatedActionOrdinal left))) at) ->
  R259PhysicalWord (cursorTrace prior) at word -> R259PhysicalWord (cursorTrace (nextCursor step)) at word
r283RetainRightSuffix {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {prior} {left} step beyond suffix =
  case r282SealedHop step of
    (hop ** (_, _, relation)) => retain hop relation beyond suffix
  where
    0 retain : (hop : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
        (cursorTrace prior) (cursorTrace (nextCursor step))) ->
      ({action : Action name key value world error} -> (hit : LocatedActionOccurrence action (cursorTrace (nextCursor step))) ->
        AdjacentSwapOrdinalRelation (locatedActionOrdinal left) (locatedActionOrdinal hit)
          (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence hop) hit))) ->
      {index : Nat} -> {word : List (Action name key value world error, RuleTag)} ->
      LTE (S (S (locatedActionOrdinal left))) index ->
      R259PhysicalWord (cursorTrace prior) index word -> R259PhysicalWord (cursorTrace (nextCursor step)) index word
    retain _ _ _ R259PhysicalNil = R259PhysicalNil
    retain hop related bound (R259PhysicalCons site later) =
      case r246TypedForwardReadback hop (actualOccurrence site) of
        (moved ** (origin, tag, _)) => R259PhysicalCons
          (MkR239MeasuredSite moved
            (uniqueAdjacentOrdinalInjective (locatedActionOrdinal left) (locatedActionOrdinal moved) _ _ _
              (related moved) (AdjacentSuffixOrdinal bound) (trans origin (actualOrdinal site)))
            (trans tag (actualRule site)))
          (retain hop related (lteSuccRight bound) later)
