module DGamma.L2R110EmptyRemoveGuard

import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R6ForcedScan

%default total
%unbound_implicits off

||| Only the declaration list of the physically looked-up retired child
||| matters at Remove. Neither the world nor a callback is identified.
export
0 emptyRemoveGuard : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  (seed, comp : Component key value world error) ->
  (source : SystemState name key value world error) ->
  (0 empty : dependencies (componentProvisions comp) = []) ->
  (0 found : lookupFiber @{ne} {name} {key} {value} {world} {error} child (registry source) =
    Just (retireFiber (freshFiber comp (ChildOf owner)))) ->
  ownChildReleaseStep ne ke seed source (ORemove child) = False
emptyRemoveGuard ne ke owner child seed comp source empty found =
  trans (cong (foundChildOverlap ke seed) found)
    (cong (any (\k => elemDec @{ke} k (dependencies (componentProvisions seed)))) empty)
