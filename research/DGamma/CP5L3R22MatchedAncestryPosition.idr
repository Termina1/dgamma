module DGamma.CP5L3R22MatchedAncestryPosition

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22CutScannerPosition
import DGamma.CP5L3R22ParentOpening
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22StampOwnerAtCut
import DGamma.CP5L3R22SurvivingMatch
import Decidable.Equality

%default total
%unbound_implicits off

||| Match along the historical ancestry at the two births. The actual live
||| stamps tell us who the parents are; the two counters, under their own
||| respective marker keys, agree by the scanner's position equation.
public export
0 l3r22MatchedAncestryPosition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {eventL, eventR : RegistrationEvent name key world error value} ->
  (pair : L3R22SurvivingMatch nameEq mapping left right eventL eventR) ->
  ( generationName (activationParentGeneration (leftMatchedActivation (retainedMatch pair))) = eventParent eventL,
    generationName (activationParentGeneration (rightMatchedActivation (retainedMatch pair))) = eventParent eventR,
    generationForward mapping (activationParentGeneration (leftMatchedActivation (retainedMatch pair))) =
      activationParentGeneration (rightMatchedActivation (retainedMatch pair)),
    childrenBornInActivation @{nameEq} (survivingActivation (retainedAtCut (cutL pair))) (indexedSurvivingChildCounts (birthIndex (cutL pair))) =
      childrenBornInActivation @{nameEq} (survivingActivation (retainedAtCut (cutR pair))) (indexedSurvivingChildCounts (birthIndex (cutR pair))) )
l3r22MatchedAncestryPosition {eventL} {eventR} pair =
  ( l3r22StampOwnerAtCut (retainedPrefix (cutL pair)) (eventParent eventL)
      (activationParentGeneration (leftMatchedActivation (retainedMatch pair))) (stampAtCut (markerL pair)),
    l3r22StampOwnerAtCut (retainedPrefix (cutR pair)) (eventParent eventR)
      (activationParentGeneration (rightMatchedActivation (retainedMatch pair))) (stampAtCut (markerR pair)),
    matchedParentGeneration (retainedMatch pair),
    trans (sym (l3r22CutScannerPosition (cutL pair)))
      (trans (matchedPerActivationPosition (retainedMatch pair)) (l3r22CutScannerPosition (cutR pair))) )
