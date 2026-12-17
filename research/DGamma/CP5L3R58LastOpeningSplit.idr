module DGamma.CP5L3R58LastOpeningSplit

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R58AdvanceSplit
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Seed the physical prefix of the surviving R48 spine at that very
||| opening, including the original checked Begin.
public export
0 l3r58LastOpeningSplit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (opening : LastOpeningResult name key world error value nameEq keyEq actor whole) ->
  appendTransitions
    (appendTransitions (traceBeforeLastOpening opening) (MoreTransitions (beginTransition (lastOpeningStep opening)) NoTransitions))
    (traceAfterLastOpening opening) = whole
l3r58LastOpeningSplit opening = l3r58AdvanceSplit (traceBeforeLastOpening opening)
  (beginTransition (lastOpeningStep opening)) (traceAfterLastOpening opening) (openingSplit opening)
