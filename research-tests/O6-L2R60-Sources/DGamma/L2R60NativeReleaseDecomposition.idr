module DGamma.L2R60NativeReleaseDecomposition

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R60NativeRemovalPrefix

%default total
%unbound_implicits off

||| Take the literal RootRoute stored after the checked Remove prefix,
||| together with exact physical factorization on that produced tail.
||| No equality to the opaque historical projection is needed.
export
0 nativeReleaseDecomposition : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} ->
  {end : SystemState name key value world error} ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots end) ->
  (stored : RootRoute {name} {key} {world} {error} {value} ne ke roots
    (MkSystemState ambient (releasedRegistry {name} {key} {world} {error} {value} ne source children)) end **
    releaseRouteTrace route = appendTransitions (nativeRemovalPrefix route) (rootRouteTrace stored))
nativeReleaseDecomposition (ReleasesDone stored) = (stored ** Refl)
nativeReleaseDecomposition {name} {key} {world} {error} {value} {ne} {ke} {ambient} {source}
  (ReleaseStep child checked tail) = case nativeReleaseDecomposition tail of
    (stored ** split) => (stored ** cong (MoreTransitions
      (Fired {before = MkSystemState ambient source} {afterState = MkSystemState ambient (deleteBinding @{ne} child source)}
        ne ke (ORemove child) ORemoveTag checked)) split)
