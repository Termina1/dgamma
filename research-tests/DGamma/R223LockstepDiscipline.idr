module DGamma.R223LockstepDiscipline

import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.R223Lockstep
import Decidable.Equality


%default total
%unbound_implicits off

||| Exact action and before-state are enough to transport only the local
||| rank/source witness at each actual registration.
export
0 lockstepRegistrationProvenance :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  {initial, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions initial leftEnd} -> {right : Transitions initial rightEnd} ->
  NativeLockstep left right -> RegistrationProvenance protocol nameEq left ->
  RegistrationProvenance protocol nameEq right
lockstepRegistrationProvenance protocol nameEq NativeTogetherEnd RegistrationProvenanceEnd =
  RegistrationProvenanceEnd
lockstepRegistrationProvenance protocol nameEq (NativeTogether {first} l r ls rs a t tails)
  (RegistrationProvenanceStep _ _ current future) =
    RegistrationProvenanceStep r rs
      (replace {p = \action => RegistrationStepProvenance protocol nameEq action first} a current)
      (lockstepRegistrationProvenance protocol nameEq tails future)

||| Recovery can arise from L-Advance only at its actual Divert/Raise tag.
||| The source and target proofs need not be the same transition witness.
export
0 lockstepRecoveryStep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {parent : name} -> {first, next : SystemState name key value world error} ->
  {l, r : Transition first next} ->
  transitionAction l = transitionAction r -> transitionTag l = transitionTag r ->
  ParentRecoveryStep parent l -> ParentRecoveryStep parent r
lockstepRecoveryStep a t (ParentLeaves occurs) = ParentLeaves (trans (sym a) occurs)
lockstepRecoveryStep a t (ParentDivertsBefore occurs) = ParentDivertsBefore (trans (sym a) occurs)
lockstepRecoveryStep a t (ParentDivertsAfter occurs tag) = ParentDivertsAfter (trans (sym a) occurs) (trans (sym t) tag)
lockstepRecoveryStep a t (ParentRaises occurs tag) = ParentRaises (trans (sym a) occurs) (trans (sym t) tag)

||| A recovery-free suffix stays recovery-free on the other actual run.
export
0 lockstepNoRecovery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {parent : name} -> {initial, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions initial leftEnd} -> {right : Transitions initial rightEnd} ->
  NativeLockstep left right -> NoParentRecovery parent left -> NoParentRecovery parent right
lockstepNoRecovery NativeTogetherEnd NoParentRecoveryEnd = NoParentRecoveryEnd
lockstepNoRecovery (NativeTogether l r ls rs a t tails) (NoParentRecoveryStep _ _ none later) =
  NoParentRecoveryStep r rs (\found => none (lockstepRecoveryStep {l = r} {r = l} (sym a) (sym t) found))
    (lockstepNoRecovery tails later)

||| Preserve the authentic child-retire position and absence of an earlier
||| parent recovery on its entire intervening suffix, not just at the end.
export
0 lockstepChildRetires :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {parent, child : name} -> {initial, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions initial leftEnd} -> {right : Transitions initial rightEnd} ->
  NativeLockstep left right -> ChildRetiresBeforeRecovery parent child left ->
  ChildRetiresBeforeRecovery parent child right
lockstepChildRetires (NativeTogether l r ls rs a t tails) (ChildRetiresNow _ _ retire) =
  ChildRetiresNow r rs (trans (sym a) retire)
lockstepChildRetires (NativeTogether l r ls rs a t tails) (ChildRetiresLater _ _ none later) =
  ChildRetiresLater r rs (\found => none (lockstepRecoveryStep {l = r} {r = l} (sym a) (sym t) found))
    (lockstepChildRetires tails later)

||| The suffix proof is rebuilt on the reached trace; only local rank and
||| yield evidence at the literally common before-state are reused.
export
0 lockstepLocalDiscipline :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  (action : Action name key value world error) -> (before : SystemState name key value world error) ->
  {next, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions next leftEnd} -> {right : Transitions next rightEnd} ->
  NativeLockstep left right -> RegistrationStepDiscipline protocol nameEq action before left ->
  RegistrationStepDiscipline protocol nameEq action before right
lockstepLocalDiscipline protocol nameEq (OInsert n Root c) before tails rank = rank
lockstepLocalDiscipline protocol nameEq (OInsert child (ChildOf parent) c) before tails
  (source, ParentDoesNotRecover none) = (source, ParentDoesNotRecover (lockstepNoRecovery tails none))
lockstepLocalDiscipline protocol nameEq (OInsert child (ChildOf parent) c) before tails
  (source, ChildRetiredBeforeParent retires) = (source, ChildRetiredBeforeParent (lockstepChildRetires tails retires))
lockstepLocalDiscipline protocol nameEq (ORetire n) before tails witness = witness
lockstepLocalDiscipline protocol nameEq (ORemove n) before tails witness = witness
lockstepLocalDiscipline protocol nameEq (LBegin n) before tails witness = witness
lockstepLocalDiscipline protocol nameEq (LAdvance n) before tails witness = witness
lockstepLocalDiscipline protocol nameEq (LDivert n) before tails witness = witness
lockstepLocalDiscipline protocol nameEq (LLeave n) before tails witness = witness
lockstepLocalDiscipline protocol nameEq (LUnload n) before tails witness = witness

||| Transfer complete registration discipline, including inverse provenance,
||| onto the actual right trace without identifying its Fired witnesses.
export
0 lockstepRegistrationDiscipline :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  {initial, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions initial leftEnd} -> {right : Transitions initial rightEnd} ->
  NativeLockstep left right -> RegistrationDiscipline protocol nameEq left ->
  RegistrationDiscipline protocol nameEq right
lockstepRegistrationDiscipline protocol nameEq NativeTogetherEnd RegistrationDisciplineEnd =
  RegistrationDisciplineEnd
lockstepRegistrationDiscipline protocol nameEq (NativeTogether {first} l r ls rs a t tails)
  (RegistrationDisciplineStep _ _ current future) =
    RegistrationDisciplineStep r rs
      (replace {p = \label => RegistrationStepDiscipline protocol nameEq label first rs} a
        (lockstepLocalDiscipline protocol nameEq (transitionAction l) first tails current))
      (lockstepRegistrationDiscipline protocol nameEq tails future)

||| The after-state and the owner read from the actual step determine the
||| active table sampled by trace component totality.
export
0 lockstepComponentsTotal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions initial leftEnd} -> {right : Transitions initial rightEnd} ->
  NativeLockstep left right -> TraceComponentsTotal nameEq keyEq left ->
  TraceComponentsTotal nameEq keyEq right
lockstepComponentsTotal nameEq keyEq NativeTogetherEnd TraceComponentsTotalEnd = TraceComponentsTotalEnd
lockstepComponentsTotal nameEq keyEq (NativeTogether l r ls rs a t tails)
  (TraceComponentsTotalStep _ _ current future) =
    TraceComponentsTotalStep r rs (\fiber, found, active => current fiber (rewrite a in found) active)
      (lockstepComponentsTotal nameEq keyEq tails future)
