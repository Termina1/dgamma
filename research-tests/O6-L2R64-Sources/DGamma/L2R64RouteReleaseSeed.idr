module DGamma.L2R64RouteReleaseSeed

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R60NativeRemovalPrefix

%default total
%unbound_implicits off

||| Native route eliminator: a real child head Remove produces the
||| production ATTACH seed, using its source cell and supplied overlap.
||| The location is assembled inside the checked constructor telescope;
||| no separately normalized pair of closed native edge equalities.
export
0 routeReleaseSeed : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  (root : Component key value world error) -> (ready : ReadyLeaf name key world error value ne owner child source) ->
  {first, end : SystemState name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} ->
  (past : Transitions first (MkSystemState ambient source)) ->
  (route : ReleaseRoute ne ke ambient source (child :: children) roots end) ->
  (shared : key) -> (0 releasedKey : Elem shared (dependencies (componentProvisions (fiberComponent (leafFiber ready))))) ->
  (0 requestedKey : Elem shared (dependencies (componentProvisions root))) ->
  AttachedRelease name key world error value ne owner (appendTransitions past (nativeRemovalPrefix route)) root
routeReleaseSeed {name} {key} {world} {error} {value} ne ke owner child ambient source root ready past route
  shared releasedKey requestedKey =
  onReleaseHead (\run => AttachedRelease name key world error value ne owner
    (appendTransitions past (nativeRemovalPrefix run)) root) route (\checked, tail =>
      MkAttachedRelease child (leafFiber ready)
        (MkLocatedActionOccurrence (MkSystemState ambient source)
          (MkSystemState ambient (deleteBinding @{ne} child source)) past
          (Fired ne ke (ORemove child) ORemoveTag checked) (nativeRemovalPrefix tail) Refl Refl)
        (leafFound ready) (leafParent ready) shared releasedKey requestedKey)
