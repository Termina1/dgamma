module DGamma.CP5L3R51LiftOriginalSpan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R51OriginalSpan
import DGamma.CP5L3R51RetainedSpan
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Prefixing the actual checked Begin preserves both the boundary certificate
||| and the very same intervening physical edges of the installed suffix.
public export
0 l3r51LiftOriginalSpan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last, origin : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  (opening : LastOpeningResult name key world error value nameEq keyEq actor tape) ->
  {actualPrefix : Transitions (openingStart opening) origin} -> {offset : Nat} ->
  L3R51RetainedSpan nameEq keyEq actor component view actualPrefix offset ->
  L3R51OriginalSpan component view opening
    (appendTransitions (traceBeforeLastOpening opening) (MoreTransitions (beginTransition (lastOpeningStep opening)) actualPrefix)) offset
l3r51LiftOriginalSpan opening (MkL3R51RetainedSpan anchor prior span split boundary width measured) =
  MkL3R51OriginalSpan anchor prior span
    (trans (appendTransitionsAssociative (traceBeforeLastOpening opening)
      (MoreTransitions (beginTransition (lastOpeningStep opening)) prior) span)
      (cong (\remaining => appendTransitions (traceBeforeLastOpening opening)
        (MoreTransitions (beginTransition (lastOpeningStep opening)) remaining)) split))
    boundary width measured
