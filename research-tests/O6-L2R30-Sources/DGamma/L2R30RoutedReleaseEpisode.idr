module DGamma.L2R30RoutedReleaseEpisode

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionPlanSuccess
import DGamma.L2R18HistoryCut
import DGamma.L2R18ReleaseInterval
import DGamma.L2R21Episode
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30SourceReleaseTail
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Decompose the *actual* deferred-A route at its final child edge. The
||| pre-A word owns the other sibling checks, and A's declaration is the
||| exact source declaration passed in, not a new selected component.
public export
record LastRoutedLeaf (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner, a : name) (ambient : world) (source : Registry name key value world error)
  (sourceA : Fiber name key value world error) (siblings : List name) (roots : List (name, Component key value world error))
  (final : SystemState name key value world error)
  (run : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (siblings ++ [a]) roots final) where
  constructor MkLastRoutedLeaf
  atA : Registry name key value world error
  beforeA : Transitions (MkSystemState ambient source) (MkSystemState ambient atA)
  0 retainedALookup : lookupFiber @{ne} a atA = Just sourceA
  0 retainedAParent : fiberParent sourceA = ChildOf owner
  0 lastCheck : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (ORemove a) (MkSystemState ambient atA) = Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} a atA))
  afterARoots : RootRoute {name} {key} {world} {error} {value} ne ke roots (MkSystemState ambient (deleteBinding @{ne} a atA)) final
  0 previousOwned : ActorLifecycleOnlyExtended ne owner beforeA
  0 previousInstalled : InstalledTrace name key world error value ne ke owner beforeA
  0 previousCount : transitionCount beforeA = length siblings
  0 routedExactSplit : appendTransitions beforeA
    (MoreTransitions (Fired ne ke (ORemove a) ORemoveTag lastCheck) (rootRouteTrace afterARoots)) = releaseRouteTrace run
