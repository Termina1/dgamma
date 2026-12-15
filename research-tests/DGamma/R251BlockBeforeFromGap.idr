module DGamma.R251BlockBeforeFromGap

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R251SerialGap
import Decidable.Equality

%default total
%unbound_implicits off

||| Adapt the exact serial gap to the nominal O19 block-order field.
public export
0 r251BlockBeforeFromGap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {earlyActor, lateActor : name} ->
  {initial, final : SystemState name key value world error} ->
  {global : Transitions initial final} ->
  (early : LocatedOpenEpisodeBlock name key world error value nameEq keyEq earlyActor global) ->
  (late : LocatedOpenEpisodeBlock name key world error value nameEq keyEq lateActor global) ->
  R251SerialGap name key world error value (prefixThroughBlock early) (traceBeforeBlock late) ->
  BlockBefore name key world error value nameEq keyEq global earlyActor lateActor early late
r251BlockBeforeFromGap early late (R251Gap gap exact) =
  MkBlockBefore gap
    (trans (cong (\part => appendTransitions part (MoreTransitions (beginTransition (blockOpening late)) NoTransitions))
      (sym exact))
      (trans (appendTransitionsAssociative (prefixThroughBlock early) gap
        (MoreTransitions (beginTransition (blockOpening late)) NoTransitions))
        (cong (\part => appendTransitions part (appendTransitions gap
          (MoreTransitions (beginTransition (blockOpening late)) NoTransitions)))
          (appendTransitionsAssociative (traceBeforeBlock early)
            (MoreTransitions (beginTransition (blockOpening early)) NoTransitions) (blockBody early)))))
