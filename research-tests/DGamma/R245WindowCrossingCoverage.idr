module DGamma.R245WindowCrossingCoverage

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R243NodePhysicalOrigin
import DGamma.R244ThirdCrossingOrigins
import DGamma.R245FourthInputOrigins
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| All four *executed* window pairs, read from linked replay results and
||| their physical origin maps. The resulting order covers exactly once the
||| local left indices [base, base+1] against right [base+2, base+3]. The left
||| interval can be a strict suffix of the true owner block.
public export
0 r245WindowCrossingCoverage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, end0, l0, m0, r0, l1, m1, r1, l2, m2, r2, l3, m3, r3 : SystemState name key value world error} ->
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
  (front3 : Transitions initial l3) -> {left3 : Transition l3 m3} -> {right3 : Transition m3 r3} ->
  {suffix3 : Transitions r3 (replayedFinal third)} -> {diamond3 : LocalRelationalDiamond name key world error value nameEq keyEq left3 right3} ->
  (fourth : AdjacentSwapResult name key world error value protocol nameEq keyEq (swappedTrace third) front3 left3 right3 suffix3 diamond3) ->
  transitionCount front0 = S (transitionCount front2) ->
  transitionCount front1 = S (transitionCount front0) ->
  transitionCount front3 = S (transitionCount front2) ->
  [ (locatedActionOrdinal (adjacentLeftNodeOccurrence first), locatedActionOrdinal (adjacentRightNodeOccurrence first)),
    (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first) (adjacentLeftNodeOccurrence second)),
     locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first) (adjacentRightNodeOccurrence second))),
    (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first)
      (replayActionOrigin (swappedOccurrenceCorrespondence second) (adjacentLeftNodeOccurrence third))),
     locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first)
      (replayActionOrigin (swappedOccurrenceCorrespondence second) (adjacentRightNodeOccurrence third)))),
    (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first)
      (replayActionOrigin (swappedOccurrenceCorrespondence second)
        (replayActionOrigin (swappedOccurrenceCorrespondence third) (adjacentLeftNodeOccurrence fourth)))),
     locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first)
      (replayActionOrigin (swappedOccurrenceCorrespondence second)
        (replayActionOrigin (swappedOccurrenceCorrespondence third) (adjacentRightNodeOccurrence fourth)))))] =
  [ (S (transitionCount front2), S (S (transitionCount front2))),
    (S (transitionCount front2), S (S (S (transitionCount front2)))),
    (transitionCount front2, S (S (transitionCount front2))),
    (transitionCount front2, S (S (S (transitionCount front2)))) ]
r245WindowCrossingCoverage front0 {left0} first front1 {left1} second front2 third front3 {left3} fourth firstSite secondSite fourthSite =
  cong2 (::) (cong2 MkPair firstSite (trans (transitionPrefixLength front0 left0) (cong S firstSite)))
    (cong2 (::) (cong2 MkPair (trans secondLeft firstSite) (trans secondRight (cong (\count => S (S count)) firstSite)))
      (cong2 (::) (cong2 MkPair (fst thirdPair) (snd thirdPair))
        (cong (\pair => [pair]) (cong2 MkPair (fst fourthPair) (snd fourthPair)))))
  where
    0 secondLeft : locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first) (adjacentLeftNodeOccurrence second)) = transitionCount front0
    secondLeft = r243NodePhysicalOrigin first (adjacentLeftNodeOccurrence second)
      (S (transitionCount front0)) (transitionCount front0) secondSite AdjacentMovedLeftOrdinal

    0 secondRight : locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first) (adjacentRightNodeOccurrence second)) = S (S (transitionCount front0))
    secondRight = r243NodePhysicalOrigin first (adjacentRightNodeOccurrence second)
      (S (S (transitionCount front0))) (S (S (transitionCount front0)))
      (trans (transitionPrefixLength front1 left1) (cong S secondSite)) (AdjacentSuffixOrdinal reflexive)

    0 thirdPair :
      (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first)
        (replayActionOrigin (swappedOccurrenceCorrespondence second) (adjacentLeftNodeOccurrence third))) = transitionCount front2,
       locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first)
        (replayActionOrigin (swappedOccurrenceCorrespondence second) (adjacentRightNodeOccurrence third))) = S (S (transitionCount front2)))
    thirdPair = r244ThirdCrossingOrigins front0 first front1 second front2 third firstSite secondSite

    0 fourthPair :
      (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first)
        (replayActionOrigin (swappedOccurrenceCorrespondence second)
          (replayActionOrigin (swappedOccurrenceCorrespondence third) (adjacentLeftNodeOccurrence fourth)))) = transitionCount front2,
       locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first)
        (replayActionOrigin (swappedOccurrenceCorrespondence second)
          (replayActionOrigin (swappedOccurrenceCorrespondence third) (adjacentRightNodeOccurrence fourth)))) = S (S (S (transitionCount front2))))
    fourthPair = r245FourthInputOrigins front0 first front1 second front2 third
      (adjacentLeftNodeOccurrence fourth) (adjacentRightNodeOccurrence fourth) firstSite secondSite fourthSite
      (trans (transitionPrefixLength front3 left3) (cong S fourthSite))
