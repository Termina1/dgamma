module DGamma.L2R108RootOwnerExclusion

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R108PacketRows

%default total
%unbound_implicits off

||| The owner actually survives to the late source, where the moving name
||| was actually absent. This exclusion does not use insertion uniqueness.
export
0 rootOwnerExclusion : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {moving : Component key value world error} -> {owner, child, root : name} ->
  {0 a, z : SystemState name key value world error} -> {0 core : Transitions a z} ->
  (0 rows : PacketRows ne ke moving owner child core) ->
  (0 late : lookupFiber @{ne} {name} {key} {world} {error} {value} root (registry z) = Nothing) -> Not (root = owner)
rootOwnerExclusion {ne} {z} (SeenRows _ _ _ _ _ _ _ _ ownerZ _) late same = case ownerZ of
  (row ** found) => absurd (trans (sym found) (replace {p = \wanted => lookupFiber @{ne} wanted (registry z) = Nothing} same late))
