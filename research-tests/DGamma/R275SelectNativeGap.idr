module DGamma.R275SelectNativeGap

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19CartesianLengthSpike

%default total
%unbound_implicits off

||| Read an occurrence of the very gap carried by an actual BlockBefore,
||| with its native global ordinal and physical membership in the gap.
public export
0 r275SelectNativeGap : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {earlyActor, lateActor : name} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (early : LocatedOpenEpisodeBlock name key world error value nameEq keyEq earlyActor tape) ->
  (late : LocatedOpenEpisodeBlock name key world error value nameEq keyEq lateActor tape) ->
  (ordered : BlockBefore name key world error value nameEq keyEq tape earlyActor lateActor early late) ->
  (slot : Nat) -> LT slot (transitionCount (betweenBlocks ordered)) ->
  (hit : O19OccurrenceAt name key world error value tape
    ((transitionCount (traceBeforeBlock early) + actorBlockTransitionCount early) + slot) **
    OccursIn (locatedTransition (atLocation hit)) (betweenBlocks ordered))
r275SelectNativeGap {tape} early late ordered slot bound =
  finish (o19SelectOrdinal (betweenBlocks ordered) slot bound)
  where
    0 front : Transitions initial (blockEnd early)
    front = appendTransitions (traceBeforeBlock early) (actorBlockTrace early)

    0 tail : Transitions (blockPreStart late) final
    tail = appendTransitions (actorBlockTrace late) (traceAfterBlock late)

    0 split : appendTransitions front (appendTransitions (betweenBlocks ordered) tail) = tape
    split = trans (appendTransitionsAssociative (traceBeforeBlock early) (actorBlockTrace early)
      (appendTransitions (betweenBlocks ordered) tail)) (o19ActualBlockSpines early late ordered)

    0 finish : O19OccurrenceAt name key world error value (betweenBlocks ordered) slot ->
      (hit : O19OccurrenceAt name key world error value tape
        ((transitionCount (traceBeforeBlock early) + actorBlockTransitionCount early) + slot) **
        OccursIn (locatedTransition (atLocation hit)) (betweenBlocks ordered))
    finish local = stamp (o19EmbedLocalOrdinal tape front (betweenBlocks ordered) tail split slot local)
      (o19EmbeddedLocalMember tape front (betweenBlocks ordered) tail split slot local)
      where
        0 stamp : (hit : O19OccurrenceAt name key world error value tape (transitionCount front + slot)) ->
          OccursIn (locatedTransition (atLocation hit)) (betweenBlocks ordered) ->
          (same : O19OccurrenceAt name key world error value tape
            ((transitionCount (traceBeforeBlock early) + actorBlockTransitionCount early) + slot) **
            OccursIn (locatedTransition (atLocation same)) (betweenBlocks ordered))
        stamp (MkO19OccurrenceAt action location at) member =
          (MkO19OccurrenceAt action location (trans at (cong (+ slot)
            (o19TransitionCountAppend (traceBeforeBlock early) (actorBlockTrace early)))) ** member)
