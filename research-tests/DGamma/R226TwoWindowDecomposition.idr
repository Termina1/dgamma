module DGamma.R226TwoWindowDecomposition

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReachedDecompositionSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off
||| The two positions select their own native windows, without comparing
||| names or asking a separate, opaque decomposition for its chosen block.
public export
twoWindowSelect :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {first, second : name} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq first trace ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq second trace ->
  (actor : name) -> Elem actor [first, second] ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor trace
twoWindowSelect firstWindow secondWindow _ Here = firstWindow
twoWindowSelect firstWindow secondWindow _ (There Here) = secondWindow
twoWindowSelect firstWindow secondWindow _ (There (There absent)) impossible
