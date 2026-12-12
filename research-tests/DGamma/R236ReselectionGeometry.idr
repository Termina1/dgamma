module DGamma.R236ReselectionGeometry

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R233PairSelection
import DGamma.R234OriginalDisposal
import DGamma.R236NativeTape
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The opening-inclusive prefix of a located block followed by its own
||| body and remainder is a double split of the original native run.
export
0 r236LocatedNativeSplit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
  (window : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner run) ->
  appendTransitions (prefixToBlockOpening window) (appendTransitions (blockBody window) (traceAfterBlock window)) = run
r236LocatedNativeSplit window =
  trans (appendTransitionsAssociative (traceBeforeBlock window)
    (MoreTransitions (beginTransition (blockOpening window)) NoTransitions)
    (appendTransitions (blockBody window) (traceAfterBlock window))) (blockDecomposition window)
