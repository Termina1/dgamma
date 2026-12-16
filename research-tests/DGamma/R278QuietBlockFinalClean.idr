module DGamma.R278QuietBlockFinalClean

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.R278BlockFinalPresent

%default total
%unbound_implicits off

||| Only with independent final quietness does the actual Active row have
||| a clean retirement bit. Presence/activity alone is insufficient.
public export
0 r278QuietBlockFinalClean :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {owner : name} ->
  {first, last : SystemState name key value world error} -> {source : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  quiet @{nameEq} @{keyEq} last = True ->
  (row : Fiber name key value world error **
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry last) = Just row, retired row = False))
r278QuietBlockFinalClean nameEq keyEq {owner} {last} block quietFinal =
  case r278BlockFinalPresent nameEq block of
    (row ** found) => (row ** (found, rowClean row found
      (trans (sym (the (supportedActiveAt @{nameEq} owner last = isActive (fiberLifecycle row)) (rewrite found in Refl)))
        (blockActiveAtFinal block))))
  where
    0 rowClean : (row : Fiber name key value world error) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry last) = Just row ->
      isActive (fiberLifecycle row) = True -> retired row = False
    rowClean (MkFiber component parent False table life) found active = Refl
    rowClean (MkFiber component parent True table (Active accumulator view)) found active =
      void (uninhabited (quietFiberFromState nameEq keyEq last quietFinal owner
        (MkFiber component parent True table (Active accumulator view)) found))
    rowClean (MkFiber component parent True table (Inactive outcome)) found active = void (uninhabited active)
    rowClean (MkFiber component parent True table (Reloading rest accumulator view)) found active = void (uninhabited active)
    rowClean (MkFiber component parent True table (Unloading accumulator view outcome)) found active = void (uninhabited active)
