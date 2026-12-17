module DGamma.R275PartitionRightImages

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R273AdditiveGap
import DGamma.R275CancelLeftLTE
import DGamma.R275NativeRightGapOrigin
import DGamma.R275OperationalRightGapWidth
import DGamma.R275OperationalTargetOrder

%default total
%unbound_implicits off

||| Conversely, every displaced source-right image is a physical member
||| of the native target gap at its exact relative tail coordinate.
public export
0 r275PartitionRightImages : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (rightIn : Elem (actorRight swap) targetOrder) -> (leftIn : Elem (actorLeft swap) targetOrder) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request (blockSwapTrace step)) ->
  (slot : Nat) -> LT slot (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence
    (nonEmptyToFiniteAdjacentSwapDerivation (nonEmptyBlockDerivation (blockSwapWholeDerivation step)))) hit) =
    transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) + slot ->
  Either (LT slot (actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn)))
    (gapPos : Nat ** (LT gapPos (transitionCount (betweenBlocks (r275OperationalTargetOrder step rightIn leftIn))),
      actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn) + gapPos = slot,
      OccursIn (locatedTransition hit) (betweenBlocks (r275OperationalTargetOrder step rightIn leftIn))))
r275PartitionRightImages {swap} {blocks} {safety} step rightIn leftIn hit slot sourceBound sourceAt =
  case isLT slot width of
    Yes inside => Left inside
    No outside => case r273AdditiveGap width slot (notLTImpliesGTE outside) of
      (gapPos ** exact) => locate gapPos exact
  where
    0 width : Nat
    width = actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn)

    0 sourceWidth : Nat
    sourceWidth = actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))

    0 sourceRightStart : Nat
    sourceRightStart = transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))

    0 gap : Transitions (blockEnd (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn))
      (blockPreStart (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn))
    gap = betweenBlocks (r275OperationalTargetOrder step rightIn leftIn)

    0 chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source (blockSwapTrace step)
    chain = nonEmptyToFiniteAdjacentSwapDerivation (nonEmptyBlockDerivation (blockSwapWholeDerivation step))

    0 gapBound : (gapPos : Nat) -> width + gapPos = slot -> LT gapPos (transitionCount gap)
    gapBound gapPos exact = r275CancelLeftLTE width
      (replace {p = \hi => LTE (width + S gapPos) hi} (sym (r275OperationalRightGapWidth step rightIn leftIn))
        (replace {p = \lo => LTE lo sourceWidth} (plusSuccRightSucc width gapPos)
          (replace {p = \at => LT at sourceWidth} (sym exact) sourceBound)))

    0 locate : (gapPos : Nat) -> width + gapPos = slot ->
      Either (LT slot width) (offset : Nat ** (LT offset (transitionCount gap), width + offset = slot,
        OccursIn (locatedTransition hit) gap))
    locate gapPos exact = case r275NativeRightGapOrigin step rightIn leftIn gapPos (gapBound gapPos exact) of
      (_ ** native ** (member, _, _, origin)) => Right (gapPos ** (gapBound gapPos exact, exact,
        o19SamePhysicalMember (o19LocatedPhysical hit) (replace {p = \at =>
          O19PhysicalAt (locatedTransition native) at (blockSwapTrace step)}
          (o19FiniteOrdinalInjective chain native hit (trans origin (trans (cong (sourceRightStart +) exact) (sym sourceAt))))
          (o19LocatedPhysical native)) member))
