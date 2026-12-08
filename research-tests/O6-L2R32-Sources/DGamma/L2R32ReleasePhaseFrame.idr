module DGamma.L2R32ReleasePhaseFrame

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R18ReleaseInterval
import DGamma.L2R18HistoryCut
import DGamma.L2R21Episode
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R31QuietPrefix
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Joint structural episode and physical cut on the actual reached chain.
||| No preceding-root phase/anchor or target placement is stored here.
public export
record RoutedReleasePhaseFrame (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner, seed : name) (comp : Component key value world error)
  (roots : List (name, Component key value world error))
  {initial, final : SystemState name key value world error} (whole : Transitions initial final) (anchor : Nat) where
  constructor MkRoutedReleasePhaseFrame
  rootBoundary : SystemState name key value world error
  reachedEpisode : ReleaseEpisode name key world error value ne ke owner comp initial rootBoundary
  reachedRoots : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) rootBoundary final
  0 reachedSplit : appendTransitions (episodePrefixTrace reachedEpisode) (rootRouteTrace reachedRoots) = whole
  0 reachedCut : transitionCount (episodePrefixTrace reachedEpisode) = anchor
