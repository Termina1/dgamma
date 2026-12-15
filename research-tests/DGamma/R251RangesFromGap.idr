module DGamma.R251RangesFromGap

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R251SerialGap
import DGamma.R251GapBoundary
import DGamma.R251BlockExclusiveOffset
import DGamma.R251OffsetDisjoint
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Range separation is a consequence of the exact native gap; it does
||| not recover order from measurements of independently located blocks.
public export
0 r251RangesFromGap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {earlyActor, lateActor : name} ->
  {initial, final : SystemState name key value world error} ->
  {global : Transitions initial final} ->
  (early : LocatedOpenEpisodeBlock name key world error value nameEq keyEq earlyActor global) ->
  (late : LocatedOpenEpisodeBlock name key world error value nameEq keyEq lateActor global) ->
  R251SerialGap name key world error value (prefixThroughBlock early) (traceBeforeBlock late) ->
  (earlyPos, latePos : Nat) ->
  LTE (S earlyPos) (S (transitionCount (blockBody early))) ->
  Not (transitionCount (traceBeforeBlock early) + earlyPos =
       transitionCount (traceBeforeBlock late) + latePos)
r251RangesFromGap early late gap earlyPos latePos inside =
  r251OffsetDisjoint (transitionCount (traceBeforeBlock early)) (transitionCount (blockBody early))
    (transitionCount (traceBeforeBlock late))
    (replace {p = \edge => LTE edge (transitionCount (traceBeforeBlock late))}
      (r251BlockExclusiveOffset early) (r251GapBoundary (prefixThroughBlock early) (traceBeforeBlock late) gap))
    earlyPos latePos inside
