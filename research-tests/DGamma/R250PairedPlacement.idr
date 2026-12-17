module DGamma.R250PairedPlacement

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R249LocatedRootFresh
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250MovedSuffix
import DGamma.R250PairedTape
import DGamma.R250PairedAligned
import DGamma.R250PairedBirthRead
import DGamma.R250PairedChildPlacement
import DGamma.R250PairedRootsBeforeLife
import DGamma.R250LeadingRootTrail
import Control.Order
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| All native A8 placement clauses, separately on each genuine tape.
||| Availability follows the actual located prefix; the child placement
||| follows its real fresh birth. No all-window decomposition is inferred.
public export
0 r250PairedPlacement : (side : Bool) -> (order : List Nat) ->
  CanonicalInputPlacement Nat R45Key Unit String R45Value r45NameEq r45KeyEq (r250Cut 12) order
    (r250PairedTape side) (r250PairedTape side)
r250PairedPlacement side order = MkCanonicalInputPlacement
  (sameExternalOrchestrationReflexiveSpike r45NameEq (r250PairedTape side)) earliest
  (r249LocatedRootFresh r45NameEq r45KeyEq (r250PairedTape side) (r250PairedAligned side))
  (\birth, lifecycle, life, owner => r250PairedRootsBeforeLife side birth lifecycle life)
  (\actor, parent, member, fiber, found, child => r250PairedChildPlacement side actor parent fiber found child)
  where
    0 prefixRead : {first, stop, last : SystemState Nat R45Key R45Value Unit String} ->
      (front : Transitions first stop) -> (tail : Transitions stop last) ->
      (ordinal : Nat) -> LT ordinal (transitionCount front) ->
      rawClosingActionAt Nat R45Key Unit String R45Value ordinal (appendTransitions front tail) =
      rawClosingActionAt Nat R45Key Unit String R45Value ordinal front
    prefixRead NoTransitions tail ordinal LTEZero impossible
    prefixRead (MoreTransitions (Fired ne ke request tag checked) rest) tail Z within = Refl
    prefixRead (MoreTransitions edge rest) tail (S ordinal) (LTESucc within) = prefixRead rest tail ordinal within

    0 initialRoot : (ordinal : Nat) -> LT ordinal 3 ->
      (actor : Nat ** payload : Component R45Key R45Value Unit String **
        rawClosingActionAt Nat R45Key Unit String R45Value ordinal (r250PairedTape side) = Just (OInsert actor Root payload))
    initialRoot Z within = (0 ** r45Parent ** Refl)
    initialRoot (S Z) within = (1 ** r45Child ** Refl)
    initialRoot (S (S Z)) within = (2 ** r45Child ** Refl)
    initialRoot (S (S (S later))) (LTESucc (LTESucc (LTESucc within))) = void (succNotLTEzero within)

    0 readLeading : {root : Nat} -> {component : Component R45Key R45Value Unit String} ->
      (birth : LocatedActionOccurrence (OInsert root Root component) (r250PairedTape side)) ->
      (ordinal : Nat) -> LT ordinal (locatedActionOrdinal birth) ->
      (actor : Nat ** payload : Component R45Key R45Value Unit String **
        rawClosingActionAt Nat R45Key Unit String R45Value ordinal (beforeActionOccurrence birth) = Just (OInsert actor Root payload))
    readLeading {root} {component} birth ordinal within =
      case initialRoot ordinal (transitive within (lteSuccLeft
        (r250PairedBirthRead side (locatedActionOrdinal birth) root Root component
          (rawClosingActionAtLocated Nat R45Key Unit String R45Value (r250PairedTape side) (OInsert root Root component) birth)))) of
        (actor ** payload ** actual) => (actor ** payload ** trans
          (sym (prefixRead (beforeActionOccurrence birth)
            (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth)) ordinal within))
          (trans (cong (rawClosingActionAt Nat R45Key Unit String R45Value ordinal)
            (actionOccurrenceDecomposition birth)) actual))

    0 earliest : {root : Nat} -> {component : Component R45Key R45Value Unit String} ->
      (birth : LocatedActionOccurrence (OInsert root Root component) (r250PairedTape side)) ->
      EarliestAvailableRootBirth Nat R45Key Unit String R45Value r45NameEq r45KeyEq (r250PairedTape side) root component birth
    earliest {component} birth = case r250LeadingRootTrail component (beforeActionOccurrence birth) (readLeading birth) of
      (trail ** (available, first)) => MkEarliestAvailableRootBirth trail available first
