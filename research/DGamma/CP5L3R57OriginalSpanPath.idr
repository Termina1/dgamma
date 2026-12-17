module DGamma.CP5L3R57OriginalSpanPath

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5L3R51OccursInLocatedPrefix
import DGamma.CP5L3R51OriginalSpan
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56FrameSegmentPath
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret the R51 intervening segment at any literal offset, including
||| one whose boundary is the previous actual yield rather than Begin.
public export
0 l3r57OriginalSpanPath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {offset : Nat} ->
  (opening : LastOpeningResult name key world error value nameEq keyEq actor tape) ->
  (located : LocatedActionOccurrence (LAdvance actor) tape) ->
  (span : L3R51OriginalSpan component view opening (beforeActionOccurrence located) offset) ->
  L3R56ForeignPath keyEq actor tape (projectEffectState @{nameEq} (originalAnchor span))
    (projectEffectState @{nameEq} (actionBeforeState located))
l3r57OriginalSpanPath {nameEq} {keyEq} {actor} opening located
    (MkL3R51OriginalSpan _ priorWithin intervening split _ _ measured) =
  l3r56FrameSegmentPath nameEq keyEq actor measured
    (\edge, occurs => l3r51OccursInLocatedPrefix located
      (appendTransitions (traceBeforeLastOpening opening) (MoreTransitions (beginTransition (lastOpeningStep opening)) priorWithin))
      intervening split edge occurs)
