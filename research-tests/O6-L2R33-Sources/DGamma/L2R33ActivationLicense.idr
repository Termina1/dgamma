module DGamma.L2R33ActivationLicense

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP3StatementChecks
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.L2R10OrdinalData
import DGamma.L2R23ChainWord
import DGamma.L2R33RegistrationPrefix
import DGamma.L2R33ActivationReplay
import Data.List
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Once a child really retires before a recovery edge, later native suffix
||| steps cannot change that historic retirement witness.
0 appendRetiresBefore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {parent, child : name} -> {0 first, middle, end : SystemState name key value world error} ->
  {0 front : Transitions first middle} -> (tail : Transitions middle end) ->
  ChildRetiresBeforeRecovery parent child front -> ChildRetiresBeforeRecovery parent child (appendTransitions front tail)
appendRetiresBefore tail (ChildRetiresNow step rest event) = ChildRetiresNow step (appendTransitions rest tail) event
appendRetiresBefore tail (ChildRetiresLater step rest safe earlier) =
  ChildRetiresLater step (appendTransitions rest tail) safe (appendRetiresBefore tail earlier)

0 appendNoRecovery : {name, key, world, error : Type} -> {value : key -> Type} ->
  {parent : name} -> {0 first, middle, end : SystemState name key value world error} ->
  {0 front : Transitions first middle} -> {tail : Transitions middle end} ->
  NoParentRecovery parent front -> NoParentRecovery parent tail -> NoParentRecovery parent (appendTransitions front tail)
appendNoRecovery NoParentRecoveryEnd after = after
appendNoRecovery {tail} (NoParentRecoveryStep step rest safe earlier) after =
  NoParentRecoveryStep step (appendTransitions rest tail) safe (appendNoRecovery earlier after)

||| Registration discipline composes on a really recovery-free native suffix.
||| The pre-existing child's inverse-retirement obligation is re-established,
||| not weakened by discarding its historical future in the prefix.
export
0 appendRecoveryFreeDiscipline : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, middle, end : SystemState name key value world error} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} ->
  {0 front : Transitions first middle} -> (tail : Transitions middle end) ->
  (0 suffixSafe : (parent : name) -> NoParentRecovery parent tail) ->
  (0 before : RegistrationDiscipline protocol ne front) -> (0 after : RegistrationDiscipline protocol ne tail) ->
  RegistrationDiscipline protocol ne (appendTransitions front tail)
appendRecoveryFreeDiscipline tail suffixSafe RegistrationDisciplineEnd after = after
appendRecoveryFreeDiscipline {name} {key} {world} {error} {value} {protocol} {ne} tail suffixSafe
  (RegistrationDisciplineStep step rest facts more) after =
  RegistrationDisciplineStep step (appendTransitions rest tail) (extendOne step rest facts)
    (appendRecoveryFreeDiscipline tail suffixSafe more after)
  where
    0 extendOne : {0 stepFrom, stepTo : SystemState name key value world error} ->
      (edge : Transition stepFrom stepTo) -> (rest : Transitions stepTo middle) ->
      RegistrationStepDiscipline protocol ne (transitionAction edge) stepFrom rest ->
      RegistrationStepDiscipline protocol ne (transitionAction edge) stepFrom (appendTransitions rest tail)
    extendOne (Fired _ _ (OInsert _ Root _) _ _) rest facts = facts
    extendOne (Fired _ _ (OInsert child (ChildOf parent) comp) _ _) rest (yield, ParentDoesNotRecover safe) =
      (yield, ParentDoesNotRecover (appendNoRecovery safe (suffixSafe parent)))
    extendOne (Fired _ _ (OInsert child (ChildOf parent) comp) _ _) rest (yield, ChildRetiredBeforeParent retired) =
      (yield, ChildRetiredBeforeParent (appendRetiresBefore tail retired))
    extendOne (Fired _ _ (ORetire _) _ _) rest facts = facts
    extendOne (Fired _ _ (ORemove _) _ _) rest facts = facts
    extendOne (Fired _ _ (LBegin _) _ _) rest facts = facts
    extendOne (Fired _ _ (LAdvance _) _ _) rest facts = facts
    extendOne (Fired _ _ (LDivert _) _ _) rest facts = facts
    extendOne (Fired _ _ (LLeave _) _ _) rest facts = facts
    extendOne (Fired _ _ (LUnload _) _ _) rest facts = facts
