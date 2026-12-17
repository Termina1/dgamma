module DGamma.R251BlockExclusiveOffset

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R251SerialAppendCount
import Decidable.Equality

%default total
%unbound_implicits off

||| Native exclusive end is the opening offset plus the opening edge
||| and the whole body. This is a structural law, not a fixture readback.
public export
0 r251BlockExclusiveOffset :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {initial, final : SystemState name key value world error} ->
  {global : Transitions initial final} ->
  (window : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor global) ->
  transitionCount (prefixThroughBlock window) =
  transitionCount (traceBeforeBlock window) + S (transitionCount (blockBody window))
r251BlockExclusiveOffset window =
  trans (cong transitionCount (appendTransitionsAssociative (traceBeforeBlock window)
    (MoreTransitions (beginTransition (blockOpening window)) NoTransitions) (blockBody window)))
    (r251SerialAppendCount (traceBeforeBlock window)
      (MoreTransitions (beginTransition (blockOpening window)) (blockBody window)))
