module DGamma.L2R85SuffixCannotReject

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R5Extensional
import DGamma.L2R5ExtensionalRetire
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R75NativeRequests
import DGamma.L2R75ReplayRejection
import DGamma.L2R76RootInsertSnapshot
import DGamma.L2R85NoRejectAtCheckedHead
import DGamma.L2R85SuffixRootAtSnapshot
import DGamma.L2R85SuffixRetireSnapshots

%default total
%unbound_implicits off

||| Refusal cannot occur along the exact restored request word. Induct on
||| the real paired frames but execute against the original reference for
||| which we have ordered snapshot agreement. No second continuation tape
||| at the new source is an input. Carry agreement to each retained success.
export
0 suffixCannotReject : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {a, b, c, d : SystemState name key value world error} ->
  {old : Transitions a b} -> {restored : Transitions c d} ->
  (0 frames : NativeSuffixFrames ne ke old restored) ->
  (current : SystemState name key value world error) ->
  (0 same : runtimeSnapshot a = runtimeSnapshot current) ->
  (0 valid : registryWellFormed @{ne} @{ke} current = True) ->
  ReplayRejection ne ke current (nativeRequests restored) -> Void
suffixCannotReject ne ke SuffixFramesEnd current same valid refusal = empty refusal
  where
    0 empty : ReplayRejection ne ke current [] -> Void
    empty (RejectedAction _) impossible
    empty (RejectedTag _ _) impossible
    empty (RejectedAfter _ _ _) impossible
suffixCannotReject {name} {key} {world} {error} {value} ne ke
    (SuffixFramesRoot {oldBefore} {oldAfter} {newRest} actor component oldChecked _ _ _ later) current same valid refusal =
  case suffixRootAtSnapshot ne ke actor component oldBefore oldAfter current oldChecked same valid of
    MkCheckedSnapshotStep target positive _ => noRejectAtCheckedHead ne ke (OInsert actor Root component) OInsertTag
      current target (nativeRequests newRest) positive
      (\next, reached, rejected => suffixCannotReject ne ke later next
        (trans (rootInsertSnapshot ne ke actor component oldBefore oldAfter OInsertTag oldChecked)
          (trans (cong add same) (sym (rootInsertSnapshot ne ke actor component current next OInsertTag reached))))
        (checkedActionTargetValid ne ke (OInsert actor Root component) current next OInsertTag reached) rejected) refusal
  where
    add : RuntimeSnapshot name key world error value -> RuntimeSnapshot name key world error value
    add (MkRuntimeSnapshot ambient entries) = MkRuntimeSnapshot ambient (Bind actor (freshFiber component Root) :: entries)
suffixCannotReject ne ke
    (SuffixFramesRetire {oldBefore} {oldAfter} {newRest} actor tag oldChecked _ _ later) current same valid refusal =
  case checkedRetireAcrossExtensional ne ke actor oldBefore oldAfter current tag oldChecked
    (snapshotIntoExtensional ne oldBefore current same) valid of
    MkCheckedExtensionalStep target positive _ => noRejectAtCheckedHead ne ke (ORetire actor) tag current target
      (nativeRequests newRest) positive
      (\next, reached, rejected => suffixCannotReject ne ke later next
        (suffixRetireSnapshots ne ke actor tag oldBefore oldAfter current next oldChecked reached same)
        (checkedActionTargetValid ne ke (ORetire actor) current next tag reached) rejected) refusal
