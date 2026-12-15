module DGamma.R275NativeRightGapOrigin

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R246TypedForwardReadback
import DGamma.R274OperationalRightStart
import DGamma.R274WholeRightCoordinate
import DGamma.R275FiniteOriginCongruent
import DGamma.R275OperationalRightGapWidth
import DGamma.R275OperationalTargetOrder
import DGamma.R275SelectNativeGap

%default total
%unbound_implicits off

||| Every native gap cell comes from the exact displaced source-right
||| tail. This reads the gap from the reached tape and joins the same-map
||| origin by physical ordinal, not action equality or an ownership claim.
public export
0 r275NativeRightGapOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (rightIn : Elem (actorRight swap) targetOrder) -> (leftIn : Elem (actorLeft swap) targetOrder) ->
  (gapPos : Nat) -> LT gapPos (transitionCount (betweenBlocks (r275OperationalTargetOrder step rightIn leftIn))) ->
  (request : Action name key value world error ** hit : LocatedActionOccurrence request (blockSwapTrace step) **
    (OccursIn (locatedTransition hit) (betweenBlocks (r275OperationalTargetOrder step rightIn leftIn)),
     locatedActionOrdinal hit = (transitionCount (traceBeforeBlock (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn)) +
       actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn)) + gapPos,
     LT (actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn) + gapPos)
       (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))),
     locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence
       (nonEmptyToFiniteAdjacentSwapDerivation (nonEmptyBlockDerivation (blockSwapWholeDerivation step)))) hit) =
       transitionCount (traceBeforeBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) +
         (actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn) + gapPos)))
r275NativeRightGapOrigin {swap} {blocks} {safety} step rightIn leftIn gapPos inGap =
  readGap (r275SelectNativeGap right left ordered gapPos inGap)
  where
    0 right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) (blockSwapTrace step)
    right = decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn

    0 left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) (blockSwapTrace step)
    left = decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn

    0 originalRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    originalRight = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)

    0 ordered : BlockBefore name key world error value nameEq keyEq (blockSwapTrace step) (actorRight swap) (actorLeft swap) right left
    ordered = r275OperationalTargetOrder step rightIn leftIn

    0 chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source (blockSwapTrace step)
    chain = nonEmptyToFiniteAdjacentSwapDerivation (nonEmptyBlockDerivation (blockSwapWholeDerivation step))

    0 slot : Nat
    slot = actorBlockTransitionCount right + gapPos

    0 slotBound : LT slot (actorBlockTransitionCount originalRight)
    slotBound = replace {p = LTE (S slot)} (r275OperationalRightGapWidth step rightIn leftIn)
      (replace {p = \at => LTE at (actorBlockTransitionCount right + transitionCount (betweenBlocks ordered))}
        (sym (plusSuccRightSucc (actorBlockTransitionCount right) gapPos))
        (plusLteMonotoneLeft (actorBlockTransitionCount right) (S gapPos) (transitionCount (betweenBlocks ordered)) inGap))

    0 readGap : (gapHit : O19OccurrenceAt name key world error value (blockSwapTrace step)
        ((transitionCount (traceBeforeBlock right) + actorBlockTransitionCount right) + gapPos) **
        OccursIn (locatedTransition (atLocation gapHit)) (betweenBlocks ordered)) ->
      (request : Action name key value world error ** hit : LocatedActionOccurrence request (blockSwapTrace step) **
        (OccursIn (locatedTransition hit) (betweenBlocks ordered),
         locatedActionOrdinal hit = (transitionCount (traceBeforeBlock right) + actorBlockTransitionCount right) + gapPos,
         LT slot (actorBlockTransitionCount originalRight),
         locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) =
           transitionCount (traceBeforeBlock originalRight) + slot))
    readGap (MkO19OccurrenceAt request hit at ** native) =
      case o19SelectBlockOrdinal originalRight slot slotBound of
        MkO19OccurrenceAt _ original originalAt => case r246TypedForwardReadback chain original of
          (image ** (before, _, _)) => (request ** hit ** (native, at, slotBound,
            trans (r275FiniteOriginCongruent chain hit image
              (trans at (trans (sym (plusAssociative (transitionCount (traceBeforeBlock right)) (actorBlockTransitionCount right) gapPos))
                (trans (cong (+ slot) (r274OperationalRightStart step rightIn))
                  (sym (r274WholeRightCoordinate (blockSwapWholeDerivation step) image slot slotBound (trans before originalAt)))))))
              (trans before originalAt)))
