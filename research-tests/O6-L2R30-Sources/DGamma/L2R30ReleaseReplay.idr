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
