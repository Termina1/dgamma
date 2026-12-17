module DGamma.R246ThreeSealedSuffix

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R246NodeSuffixInterval
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a reached continuation interval through the three actual
||| adjacent seals; the end of the crossed band is relative to their
||| common terminal cut. Neither site-list extraction nor a fourth node
||| is needed. The original upper bound is obtained through the seals.
public export
0 r246ThreeSealedSuffix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, end0, l0, m0, r0, l1, m1, r1, l2, m2, r2 : SystemState name key value world error} ->
  {source : Transitions initial end0} ->
  (front0 : Transitions initial l0) -> {left0 : Transition l0 m0} -> {right0 : Transition m0 r0} ->
  {suffix0 : Transitions r0 end0} -> {diamond0 : LocalRelationalDiamond name key world error value nameEq keyEq left0 right0} ->
  (first : AdjacentSwapResult name key world error value protocol nameEq keyEq source front0 left0 right0 suffix0 diamond0) ->
  (front1 : Transitions initial l1) -> {left1 : Transition l1 m1} -> {right1 : Transition m1 r1} ->
  {suffix1 : Transitions r1 (replayedFinal first)} -> {diamond1 : LocalRelationalDiamond name key world error value nameEq keyEq left1 right1} ->
  (second : AdjacentSwapResult name key world error value protocol nameEq keyEq (swappedTrace first) front1 left1 right1 suffix1 diamond1) ->
  (front2 : Transitions initial l2) -> {left2 : Transition l2 m2} -> {right2 : Transition m2 r2} ->
  {suffix2 : Transitions r2 (replayedFinal second)} -> {diamond2 : LocalRelationalDiamond name key world error value nameEq keyEq left2 right2} ->
  (third : AdjacentSwapResult name key world error value protocol nameEq keyEq (swappedTrace second) front2 left2 right2 suffix2 diamond2) ->
  transitionCount front0 = S (transitionCount front2) ->
  transitionCount front1 = S (transitionCount front0) ->
  (low, high : Nat) -> LTE (S (S (S (S (transitionCount front2))))) low ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action (swappedTrace third)) ->
  LTE low (locatedActionOrdinal hit) -> LT (locatedActionOrdinal hit) high ->
  (ordinal : LocatedActionOccurrence action source **
    (ordinal = replayActionOrigin (swappedOccurrenceCorrespondence first)
      (replayActionOrigin (swappedOccurrenceCorrespondence second) (replayActionOrigin (swappedOccurrenceCorrespondence third) hit)),
     locatedActionOrdinal ordinal = locatedActionOrdinal hit,
     LTE low (locatedActionOrdinal ordinal), LT (locatedActionOrdinal ordinal) high,
     transitionTag (locatedTransition ordinal) = transitionTag (locatedTransition hit)))
r246ThreeSealedSuffix front0 first front1 second front2 third firstCut secondCut low high beyond hit lower upper =
  case r246NodeSuffixInterval third low high
    (transitive (lteSuccRight (lteSuccRight reflexive)) beyond) hit lower upper of
    (thirdIndex, thirdLow, thirdHigh, thirdTag) =>
      case r246NodeSuffixInterval second low high
        (replace {p = \n => LTE (S (S n)) low} (sym (trans secondCut (cong S firstCut))) beyond)
        (replayActionOrigin (swappedOccurrenceCorrespondence third) hit) thirdLow thirdHigh of
        (secondIndex, secondLow, secondHigh, secondTag) =>
          case r246NodeSuffixInterval first low high
            (replace {p = \n => LTE (S (S n)) low} (sym firstCut) (transitive (lteSuccRight reflexive) beyond))
            (replayActionOrigin (swappedOccurrenceCorrespondence second) (replayActionOrigin (swappedOccurrenceCorrespondence third) hit))
            secondLow secondHigh of
            (firstIndex, firstLow, firstHigh, firstTag) =>
              (replayActionOrigin (swappedOccurrenceCorrespondence first)
                (replayActionOrigin (swappedOccurrenceCorrespondence second) (replayActionOrigin (swappedOccurrenceCorrespondence third) hit)) **
               (Refl, trans firstIndex (trans secondIndex thirdIndex), firstLow, firstHigh, trans firstTag (trans secondTag thirdTag)))
