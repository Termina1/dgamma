module DGamma.R274OperationalRightStart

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
import DGamma.R274WholeRightCoordinate

%default total
%unbound_implicits off

||| Authenticate the reached right actor's block start through its
||| genuine mapped Begin, not merely its membership in targetOrder.
public export
0 r274OperationalRightStart : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (member : Elem (actorRight swap) targetOrder) ->
  transitionCount (traceBeforeBlock (decomposedBlock (blockSwapBlocks step) (actorRight swap) member)) =
    transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
r274OperationalRightStart {swap} {blocks} {safety} step member =
  case r246TypedForwardReadback (nonEmptyToFiniteAdjacentSwapDerivation (nonEmptyBlockDerivation (blockSwapWholeDerivation step)))
      (openingOccurrence (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) of
    (hit ** (original, _, _)) => trans (sym (r274BlockOpeningCoordinate (decomposedBlock (blockSwapBlocks step) (actorRight swap) member)
      (replayAligned (blockSwapPremises step)) hit))
      (trans (r274WholeRightCoordinate (blockSwapWholeDerivation step) hit Z (LTESucc LTEZero)
        (trans original (sym (plusZeroRightNeutral (transitionCount (traceBeforeBlock
          (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))))))
        (plusZeroRightNeutral (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))))
  where
    0 openingOccurrence : (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source) ->
      LocatedActionOccurrence (LBegin (actorRight swap)) source
    openingOccurrence block = MkLocatedActionOccurrence (blockPreStart block) (blockStart block)
      (traceBeforeBlock block) (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block))
      Refl (blockDecomposition block)
