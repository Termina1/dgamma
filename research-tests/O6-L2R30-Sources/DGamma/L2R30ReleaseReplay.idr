module DGamma.L2R30ReleaseReplay

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP4DeletionCommuteCore
import DGamma.L2R10PhaseScan
import DGamma.L2R15OperationSnapshots
import DGamma.L2R18NativePassage
import DGamma.L2R29ChildSquare
import DGamma.L2R30LeafFrames
import DGamma.L2R30OwnedSquare
import DGamma.L2R30ReleaseRoutes
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Deleting the same name preserves the exact ordered runtime observation
||| across different uniqueness proofs at the old and new replay cursors.
export
0 deleteCutCoherent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (child : name) -> (ambient : world) -> (left, right : Registry name key value world error) ->
  (0 same : runtimeSnapshot {name} {key} {world} {error} {value} (MkSystemState ambient left) = runtimeSnapshot (MkSystemState ambient right)) ->
  runtimeSnapshot {name} {key} {world} {error} {value} (MkSystemState ambient (deleteBinding @{ne} child left)) =
  runtimeSnapshot (MkSystemState ambient (deleteBinding @{ne} child right))
deleteCutCoherent ne child ambient left right same =
  trans (nativeDeleteSnapshot ne child ambient left)
    (trans (cong (\view => MkRuntimeSnapshot ambient (deleteEntries @{ne} child (snapshotBindings view))) same)
      (sym (nativeDeleteSnapshot ne child ambient right)))

||| Skip a genuinely internal child edge on both sides, using the native
||| source owner evidence, not the action kind alone.
export
0 internalReleaseFrame : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (owner : name) ->
  {left, leftNext, leftEnd, right, rightNext, rightEnd : SystemState name key value world error} ->
  (l : Transition left leftNext) -> (r : Transition right rightNext) ->
  (ls : Transitions leftNext leftEnd) -> (rs : Transitions rightNext rightEnd) ->
  (0 ownL : phaseActionOwner {name} {key} {world} {error} {value} ne left (transitionAction l) = Just owner) ->
  (0 ownR : phaseActionOwner {name} {key} {world} {error} {value} ne right (transitionAction r) = Just owner) ->
  (0 rest : SameExternalOrchestration ne ls rs) ->
  SameExternalOrchestration ne (MoreTransitions l ls) (MoreTransitions r rs)
internalReleaseFrame ne owner l r ls rs ownL ownR rest =
  SkipLeftInternal l ls (\root => absurd (trans (sym (rootInputHasNoPhaseOwner ne l root)) ownL))
    (SkipRightInternal r rs (\root => absurd (trans (sym (rootInputHasNoPhaseOwner ne r root)) ownR)) rest)

||| Replay the untouched physical suffix after a local exchange. The
||| endpoint and path are produced; no alternate applicability is supplied.
export
0 replayReleaseRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner : name) -> (ambient : world) ->
  (source, current : Registry name key value world error) ->
  {children : List name} -> {roots : List (name, Component key value world error)} -> {final : SystemState name key value world error} ->
  (original : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots final) ->
  LeafRoster {name} {key} {world} {error} {value} ne owner source children ->
  LeafRoster {name} {key} {world} {error} {value} ne owner current children ->
  (0 same : runtimeSnapshot {name} {key} {world} {error} {value} (MkSystemState ambient source) = runtimeSnapshot (MkSystemState ambient current)) ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient current) = True) ->
  (end : SystemState name key value world error **
    route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient current children roots end **
    (SameExternalOrchestration ne (releaseRouteTrace original) (releaseRouteTrace route),
     runtimeSnapshot final = runtimeSnapshot end))
replayReleaseRoute ne ke owner ambient source current (ReleasesDone births) LeafRosterEnd LeafRosterEnd same valid =
  case replayRootRoute ne ke (MkSystemState ambient current) births same valid of
    (end ** route ** evidence) => (end ** ReleasesDone route ** evidence)
replayReleaseRoute {name} {key} {world} {error} {value} ne ke owner ambient source current
  (ReleaseStep child old next) (LeafRosterMore hereL freshL tailL) (LeafRosterMore hereR freshR tailR) same valid =
  case replayReleaseRoute ne ke owner ambient (deleteBinding @{ne} child source) (deleteBinding @{ne} child current) next
    (rosterAfterDelete ne owner child source freshL tailL) (rosterAfterDelete ne owner child current freshR tailR)
    (deleteCutCoherent ne child ambient source current same)
    (checkedActionTargetValid ne ke (ORemove child) (MkSystemState ambient current)
      (MkSystemState ambient (deleteBinding @{ne} child current)) ORemoveTag now) of
    (end ** route ** (ext, snaps)) =>
      (end ** ReleaseStep child now route **
        (internalReleaseFrame ne owner (Fired ne ke (ORemove child) ORemoveTag old) (Fired ne ke (ORemove child) ORemoveTag now)
          (releaseRouteTrace next) (releaseRouteTrace route)
          (readyOwner ne ambient source owner child hereL) (readyOwner ne ambient current owner child hereR) ext,
         snaps))
  where
    0 now : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
      (ORemove child) (MkSystemState ambient current) = Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} child current))
    now = checkReadyLeaf ne ke owner child ambient current hereR valid
