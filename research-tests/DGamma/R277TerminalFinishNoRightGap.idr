module DGamma.R277TerminalFinishNoRightGap

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R272ClearExcludesLife
import DGamma.R275OperationalTargetOrder
import DGamma.R277GapInRightExterior
import DGamma.R277TerminalFinishGapHit

%default total
%unbound_implicits off

||| Independently observing typed Finish in the terminal source-right slot
||| forces the actual reached gap to be empty. No such terminal shape is
||| inferred from the legacy grammar or from an opaque placement projection.
public export
0 r277TerminalFinishNoRightGap :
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
  transitionCount (betweenBlocks (r275OperationalTargetOrder step rightIn leftIn)) = Z
r277TerminalFinishNoRightGap {swap} step rightIn leftIn terminal finish lastOfRight =
  excludePositive (transitionCount (betweenBlocks ordered)) Refl
  where
    0 right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) (blockSwapTrace step)
    right = decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn

    0 left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) (blockSwapTrace step)
    left = decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn

    0 ordered : BlockBefore name key world error value nameEq keyEq (blockSwapTrace step) (actorRight swap) (actorLeft swap) right left
    ordered = r275OperationalTargetOrder step rightIn leftIn

    0 excludePositive : (observed : Nat) -> transitionCount (betweenBlocks ordered) = observed ->
      transitionCount (betweenBlocks ordered) = Z
    excludePositive Z exact = exact
    excludePositive (S slot) exact = case r277TerminalFinishGapHit step rightIn leftIn terminal finish lastOfRight slot exact of
      (_ ** hit ** (inGap, request, _)) => void (r272ClearExcludesLife (noLaterLifecycle right)
        (o19LocateNativeOccurrence (traceAfterBlock right) (locatedTransition hit)
          (r277GapInRightExterior right left ordered (locatedTransition hit) inGap) (LAdvance (actorRight swap)) request)
        Refl Refl)
