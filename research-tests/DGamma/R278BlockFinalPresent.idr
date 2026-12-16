module DGamma.R278BlockFinalPresent

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| Final activity of a located original block implies presence, not a
||| clean retirement flag. Observe the actual full-source final lookup.
public export
0 r278BlockFinalPresent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} -> {owner : name} ->
  {first, last : SystemState name key value world error} -> {source : Transitions first last} ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source ->
  (row : Fiber name key value world error ** lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry last) = Just row)
r278BlockFinalPresent {name} {key} {world} {error} {value} nameEq {owner} {last} block =
  consume (lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry last)) Refl
  where
    0 consume : (observed : Maybe (Fiber name key value world error)) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry last) = observed ->
      (row : Fiber name key value world error ** lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry last) = Just row)
    consume (Just row) found = (row ** found)
    consume Nothing absent = void (uninhabited (trans (sym (the (supportedActiveAt @{nameEq} owner last = False)
      (rewrite absent in Refl))) (blockActiveAtFinal block)))
