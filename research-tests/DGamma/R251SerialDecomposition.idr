module DGamma.R251SerialDecomposition

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R251SerialTiling
import DGamma.R251SerialWindow
import DGamma.R251AllSerialGaps
import DGamma.R251BlockBeforeFromGap
import DGamma.R251RangesFromGap
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce nominal O19 geometry from one physical serial tiling. The
||| coverage argument is about this same tape, not a window-order premise.
public export
0 r251SerialDecomposition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {order : List name} ->
  {initial, cursor, final : SystemState name key value world error} ->
  {leading : Transitions initial cursor} -> {remaining : Transitions cursor final} ->
  (tiles : R251SerialTiling nameEq keyEq order leading remaining) ->
  (global : Transitions initial final) ->
  (0 exact : appendTransitions leading remaining = global) ->
  UniqueKeys order -> LifecycleActorsCovered order global ->
  ActorBlockDecomposition name key world error value nameEq keyEq order global
r251SerialDecomposition tiles global exact unique covered =
  MkActorBlockDecomposition (r251SerialWindow tiles global exact)
    (\earlier, later, early, late, ordered => r251BlockBeforeFromGap
      (r251SerialWindow tiles global exact earlier early) (r251SerialWindow tiles global exact later late)
      (r251AllSerialGaps tiles global exact unique earlier later early late ordered))
    (\earlier, later, early, late, ordered, earlyPos, latePos, earlyInside, _ => r251RangesFromGap
      (r251SerialWindow tiles global exact earlier early) (r251SerialWindow tiles global exact later late)
      (r251AllSerialGaps tiles global exact unique earlier later early late ordered) earlyPos latePos earlyInside)
    covered
