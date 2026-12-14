module DGamma.L2R60NativeRemovalPrefixCount

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R60NativeRemovalPrefix

%default total
%unbound_implicits off

||| This is the physical count of the Remove prefix, taken from checked
||| ReleaseStep constructors (not a lifecycle roster cardinality).
export
0 nativeRemovalPrefixCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} ->
  {end : SystemState name key value world error} ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots end) ->
  transitionCount (nativeRemovalPrefix route) = length children
nativeRemovalPrefixCount (ReleasesDone _) = Refl
nativeRemovalPrefixCount (ReleaseStep _ _ tail) = cong S (nativeRemovalPrefixCount tail)
