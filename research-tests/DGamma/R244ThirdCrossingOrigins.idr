module DGamma.R244ThirdCrossingOrigins

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R243NodePhysicalOrigin
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose the two prior sealed maps at the executed third node's input
||| occurrences. Only the exact prefix counts govern the ordinal calculation;
||| no comparison of action payloads or term equality of occurrence proofs.
public export
0 r244ThirdCrossingOrigins :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, end0, l0, m0, r0, l1, m1, r1, l2, m2, r2 : SystemState name key value world error} ->
  {source : Transitions initial end0} ->
  (front0 : Transitions initial l0) -> {left0 : Transition l0 m0} -> {right0 : Transition m0 r0} ->
  {suffix0 : Transitions r0 end0} -> {diamond0 : LocalRelationalDiamond name key world error value nameEq keyEq left0 right0} ->
  (firstNode : AdjacentSwapResult name key world error value protocol nameEq keyEq source front0 left0 right0 suffix0 diamond0) ->
  (front1 : Transitions initial l1) -> {left1 : Transition l1 m1} -> {right1 : Transition m1 r1} ->
  {suffix1 : Transitions r1 (replayedFinal firstNode)} -> {diamond1 : LocalRelationalDiamond name key world error value nameEq keyEq left1 right1} ->
  (secondNode : AdjacentSwapResult name key world error value protocol nameEq keyEq (swappedTrace firstNode) front1 left1 right1 suffix1 diamond1) ->
  (front2 : Transitions initial l2) -> {left2 : Transition l2 m2} -> {right2 : Transition m2 r2} ->
  {suffix2 : Transitions r2 (replayedFinal secondNode)} -> {diamond2 : LocalRelationalDiamond name key world error value nameEq keyEq left2 right2} ->
  (thirdNode : AdjacentSwapResult name key world error value protocol nameEq keyEq (swappedTrace secondNode) front2 left2 right2 suffix2 diamond2) ->
  transitionCount front0 = S (transitionCount front2) ->
  transitionCount front1 = S (transitionCount front0) ->
  (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence firstNode)
     (replayActionOrigin (swappedOccurrenceCorrespondence secondNode) (adjacentLeftNodeOccurrence thirdNode))) = transitionCount front2,
   locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence firstNode)
     (replayActionOrigin (swappedOccurrenceCorrespondence secondNode) (adjacentRightNodeOccurrence thirdNode))) = S (S (transitionCount front2)))
r244ThirdCrossingOrigins front0 firstNode front1 secondNode front2 {left2} thirdNode firstCut secondCut =
  (r243NodePhysicalOrigin firstNode (replayActionOrigin (swappedOccurrenceCorrespondence secondNode) (adjacentLeftNodeOccurrence thirdNode))
    (transitionCount front2) (transitionCount front2)
    (r243NodePhysicalOrigin secondNode (adjacentLeftNodeOccurrence thirdNode) (transitionCount front2) (transitionCount front2)
      Refl (replace {p = \n => AdjacentSwapOrdinalRelation n (transitionCount front2) (transitionCount front2)}
        (sym (trans secondCut (cong S firstCut))) (AdjacentPrefixOrdinal (lteSuccRight reflexive))))
    (replace {p = \n => AdjacentSwapOrdinalRelation n (transitionCount front2) (transitionCount front2)}
      (sym firstCut) (AdjacentPrefixOrdinal reflexive)),
   r243NodePhysicalOrigin firstNode (replayActionOrigin (swappedOccurrenceCorrespondence secondNode) (adjacentRightNodeOccurrence thirdNode))
    (S (transitionCount front2)) (S (S (transitionCount front2)))
    (r243NodePhysicalOrigin secondNode (adjacentRightNodeOccurrence thirdNode) (S (transitionCount front2)) (S (transitionCount front2))
      (transitionPrefixLength front2 left2) (replace {p = \n => AdjacentSwapOrdinalRelation n (S (transitionCount front2)) (S (transitionCount front2))}
        (sym (trans secondCut (cong S firstCut))) (AdjacentPrefixOrdinal reflexive)))
    (replace {p = \n => AdjacentSwapOrdinalRelation n (S (transitionCount front2)) (S (S (transitionCount front2)))}
      (sym firstCut) AdjacentMovedRightOrdinal))
