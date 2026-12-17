module DGamma.CP5L3R48InstalledAppendPrefix

import DGamma.Calculus
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Take an exact physical prefix of an installed suffix, retaining the
||| actual installed bit also at the new terminal cut.
public export
0 l3r48InstalledAppendPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, middle, last : SystemState name key value world error} ->
  (prior : Transitions first middle) -> (later : Transitions middle last) ->
  InstalledTrace name key world error value nameEq keyEq actor (appendTransitions prior later) ->
  InstalledTrace name key world error value nameEq keyEq actor prior
l3r48InstalledAppendPrefix NoTransitions _ installed = InstalledEnd (installedTraceStart installed)
l3r48InstalledAppendPrefix (MoreTransitions (Fired nameEq keyEq action tag checked) prior) later
    (InstalledStep action tag checked (appendTransitions prior later) sourceInstalled installed) =
  InstalledStep action tag checked prior sourceInstalled (l3r48InstalledAppendPrefix prior later installed)
