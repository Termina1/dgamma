module DGamma.R277TerminalFinishGapHit

import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R275NativeRightGapOrigin
import DGamma.R275OperationalRightGapWidth
import DGamma.R275OperationalTargetOrder

%default total
%unbound_implicits off

||| Were the actual gap positive, its last native cell would inherit the
||| typed source terminal Finish through the same operational origin map.
public export
0 r277TerminalFinishGapHit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks bundle safety) ->
  (rightIn : Elem (actorRight swap) targetOrder) -> (leftIn : Elem (actorLeft swap) targetOrder) ->
  (terminal : LocatedActionOccurrence (LAdvance (actorRight swap))
    (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))) ->
  transitionTag (locatedTransition terminal) = LFinishTag ->
  S (locatedActionOrdinal terminal) = actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) ->
  (lastSlot : Nat) -> transitionCount (betweenBlocks (r275OperationalTargetOrder step rightIn leftIn)) = S lastSlot ->
  (request : Action name key value world error ** hit : LocatedActionOccurrence request (blockSwapTrace step) **
    (OccursIn (locatedTransition hit) (betweenBlocks (r275OperationalTargetOrder step rightIn leftIn)),
     transitionAction (locatedTransition hit) = LAdvance (actorRight swap), transitionTag (locatedTransition hit) = LFinishTag))
r277TerminalFinishGapHit {swap} {source} {blocks} {safety} step rightIn leftIn terminal finish lastOfRight lastSlot positive =
  case r275NativeRightGapOrigin step rightIn leftIn lastSlot
    (replace {p = LT lastSlot} (sym positive) reflexive) of
      (request ** hit ** (inGap, _, _, originAt)) =>
        case o19EmbedLocatedTagged source (traceBeforeBlock sourceRight) (actorBlockTrace sourceRight) (traceAfterBlock sourceRight)
          (blockDecomposition sourceRight) terminal of
            (actualTerminal ** (terminalAt, terminalTag)) =>
              case o19SamePhysicalLabels
                (replace {p = \at => O19PhysicalAt (locatedTransition (origin hit)) at source}
                  (trans originAt (trans (cong (transitionCount (traceBeforeBlock sourceRight) +) lastIsTerminal) (sym terminalAt)))
                  (o19LocatedPhysical (origin hit)))
                (o19LocatedPhysical actualTerminal) of
                  (actionSame, tagSame, _) => (request ** hit ** (inGap,
                    trans (locatedAction hit) (trans (sym (locatedAction (origin hit))) (trans actionSame (locatedAction actualTerminal))),
                    trans (sym (replayActionTagPreserved (finiteDerivationOccurrenceCorrespondence chain) hit))
                      (trans tagSame (trans terminalTag finish))))
  where
    0 sourceRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    sourceRight = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)

    0 reachedWidth : Nat
    reachedWidth = actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn)

    0 lastIsTerminal : reachedWidth + lastSlot = locatedActionOrdinal terminal
    lastIsTerminal = successorEqualityInjective (trans (plusSuccRightSucc reachedWidth lastSlot)
      (trans (cong (reachedWidth +) (sym positive)) (trans (r275OperationalRightGapWidth step rightIn leftIn) (sym lastOfRight))))

    0 chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source (blockSwapTrace step)
    chain = nonEmptyToFiniteAdjacentSwapDerivation (nonEmptyBlockDerivation (blockSwapWholeDerivation step))

    0 origin : {request : Action name key value world error} -> LocatedActionOccurrence request (blockSwapTrace step) ->
      LocatedActionOccurrence request source
    origin hit = replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit
