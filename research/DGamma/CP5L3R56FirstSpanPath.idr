module DGamma.CP5L3R56FirstSpanPath

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5L3R51OccursInLocatedPrefix
import DGamma.CP5L3R51OffsetBoundary
import DGamma.CP5L3R51OriginalSpan
import DGamma.CP5L3R56ComposePath
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56FrameSegmentPath
import DGamma.CP5L3R56LastOpeningPath
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| At literal offset zero the R51 prior own boundary is the surviving
||| Begin, so both path pieces meet there, with no preceding own yield.
public export
0 l3r56FirstSpanPath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  (opening : LastOpeningResult name key world error value nameEq keyEq actor tape) ->
  (located : LocatedActionOccurrence (LAdvance actor) tape) ->
  L3R51OriginalSpan component view opening (beforeActionOccurrence located) Z ->
  (0 empty : bindings (registry first) = []) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  TraceIndependent name key world error value keyEq tape ->
  L3R56ForeignPath keyEq actor tape (projectEffectState @{nameEq} first)
    (projectEffectState @{nameEq} (actionBeforeState located))
l3r56FirstSpanPath {nameEq} {keyEq} {actor} opening located
    (MkL3R51OriginalSpan _ _ intervening split (L3R51AtOpening _ _ _ _ _) _ measured) empty aligned independent =
  l3r56ComposePath (l3r56LastOpeningPath nameEq keyEq actor opening empty aligned independent)
    (l3r56FrameSegmentPath nameEq keyEq actor measured
      (\edge, occurs => l3r51OccursInLocatedPrefix located
        (appendTransitions (traceBeforeLastOpening opening) (MoreTransitions (beginTransition (lastOpeningStep opening)) NoTransitions))
        intervening split edge occurs))
