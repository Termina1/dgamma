module DGamma.L2R60NativeRemovalPrefix

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase

%default total
%unbound_implicits off

||| Take exactly the checked Remove prefix of an observed native route.
||| The physical end is the source of the very RootRoute stored after it.
public export
0 nativeRemovalPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} ->
  {end : SystemState name key value world error} ->
  ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots end ->
  Transitions
    (the (SystemState name key value world error) (MkSystemState ambient source))
    (the (SystemState name key value world error)
      (MkSystemState ambient (releasedRegistry {name} {key} {world} {error} {value} ne source children)))
nativeRemovalPrefix (ReleasesDone _) = NoTransitions
nativeRemovalPrefix {ne} {ke} (ReleaseStep child checked tail) =
  MoreTransitions (Fired ne ke (ORemove child) ORemoveTag checked) (nativeRemovalPrefix tail)
