module DGamma.L2R53ReplaceRootSuffix

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase

%default total
%unbound_implicits off

||| Keep every already checked release step; replace only the root tail.
||| The new ordered births must be checked at the actual post-removal cut.
public export
0 replaceReleaseRoots : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} ->
  {start : Registry name key value world error} -> {removed : List name} ->
  {oldRoots, newRoots : List (name, Component key value world error)} ->
  {oldEnd, newEnd : SystemState name key value world error} ->
  ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient start removed oldRoots oldEnd ->
  RootRoute {name} {key} {world} {error} {value} ne ke newRoots
    (MkSystemState ambient (releasedRegistry {name} {key} {world} {error} {value} ne start removed)) newEnd ->
  ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient start removed newRoots newEnd
replaceReleaseRoots (ReleasesDone _) new = ReleasesDone new
replaceReleaseRoots (ReleaseStep actor ran more) new = ReleaseStep actor ran (replaceReleaseRoots more new)
