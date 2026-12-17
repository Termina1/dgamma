module DGamma.R275OperationalLeftStart

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R246TypedForwardReadback
import DGamma.R274BlockOpeningCoordinate
import DGamma.R275WholeLeftCoordinate

%default total
%unbound_implicits off

||| Authenticate the reached left actor's block start through its
||| genuine mapped Begin, not merely its membership in targetOrder.
public export
0 r275OperationalLeftStart : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (member : Elem (actorLeft swap) targetOrder) ->
  transitionCount (traceBeforeBlock (decomposedBlock (blockSwapBlocks step) (actorLeft swap) member)) =
    transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) +
    actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
r275OperationalLeftStart {swap} {blocks} {safety} step member =
  case r246TypedForwardReadback (nonEmptyToFiniteAdjacentSwapDerivation (nonEmptyBlockDerivation (blockSwapWholeDerivation step)))
      (openingOccurrence (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) of
    (hit ** (original, _, _)) => trans (sym (r274BlockOpeningCoordinate (decomposedBlock (blockSwapBlocks step) (actorLeft swap) member)
      (replayAligned (blockSwapPremises step)) hit))
      (trans (r275WholeLeftCoordinate (blockSwapWholeDerivation step) hit Z (LTESucc LTEZero)
        (trans original (sym (plusZeroRightNeutral (transitionCount (traceBeforeBlock
          (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))))))
        (plusZeroRightNeutral (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) +
          actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))))
  where
    0 openingOccurrence : (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source) ->
      LocatedActionOccurrence (LBegin (actorLeft swap)) source
    openingOccurrence block = MkLocatedActionOccurrence (blockPreStart block) (blockStart block)
      (traceBeforeBlock block) (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block))
      Refl (blockDecomposition block)
