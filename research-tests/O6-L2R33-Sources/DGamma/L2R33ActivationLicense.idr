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

import DGamma.CP5ConfluenceLocalDiamondSpike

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

||| Only successful L-Begin/L-Finish edges. Neither LAdvance is LDivert or
||| LRaise, even if a queried parent equals that leaf's actual actor.
export
0 activationNoRecovery : {0 source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (extension : LeafActivations source) -> (parent : Nat) -> NoParentRecovery parent (activationTrace extension)
activationNoRecovery ext parent =
  NoParentRecoveryStep _ _ beginSafe (NoParentRecoveryStep _ _ finishSafe
    (NoParentRecoveryStep _ _ beginSafe (NoParentRecoveryStep _ _ finishSafe NoParentRecoveryEnd)))
  where
    0 beginSafe : {0 before, after : SystemState Nat Bool (\key => Unit) Unit String} -> {n : Nat} ->
      {0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin n) before = Just (LBeginTag, after)} ->
      ParentRecoveryStep parent (Fired {before = before} {afterState = after} (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin n) LBeginTag checked) -> Void
    beginSafe (ParentLeaves eq) = case eq of Refl impossible
    beginSafe (ParentDivertsBefore eq) = case eq of Refl impossible
    beginSafe (ParentDivertsAfter eq _) = case eq of Refl impossible
    beginSafe (ParentRaises eq _) = case eq of Refl impossible
    0 finishSafe : {0 before, after : SystemState Nat Bool (\key => Unit) Unit String} -> {n : Nat} ->
      {0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance n) before = Just (LFinishTag, after)} ->
      ParentRecoveryStep parent (Fired {before = before} {afterState = after} (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance n) LFinishTag checked) -> Void
    finishSafe (ParentLeaves eq) = case eq of Refl impossible
    finishSafe (ParentDivertsBefore eq) = case eq of Refl impossible
    finishSafe (ParentDivertsAfter _ eq) = case eq of Refl impossible
    finishSafe (ParentRaises _ eq) = case eq of Refl impossible

export
0 activationDiscipline : {0 source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (protocol : RegistrationProtocol Bool (\k => Unit) Unit String) ->
  (extension : LeafActivations source) -> RegistrationDiscipline protocol (fst fixtureDictionaries) (activationTrace extension)
activationDiscipline protocol ext = RegistrationDisciplineStep _ _ ()
  (RegistrationDisciplineStep _ _ () (RegistrationDisciplineStep _ _ ()
    (RegistrationDisciplineStep _ _ () RegistrationDisciplineEnd)))

export
0 noActivationChildBirth : {0 source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (ext : LeafActivations source) -> All (\a => nonChildInsert a = True) (chainWord (activationTrace ext))
noActivationChildBirth ext = Refl :: Refl :: Refl :: Refl :: []

||| Two native four-edge extensions carry no root orchestration inputs.
||| The skipped transitions are the actual checked suffixes of each run.
export
0 activationsHaveSameInputs : {0 left, right : SystemState Nat Bool (\key => Unit) Unit String} ->
  (original : LeafActivations left) -> (canonical : LeafActivations right) ->
  SameExternalOrchestration (fst fixtureDictionaries) (activationTrace original) (activationTrace canonical)
activationsHaveSameInputs original canonical =
  SkipLeftInternal _ _ (lifecycleCannotBeRoot _ Refl)
  (SkipLeftInternal _ _ (lifecycleCannotBeRoot _ Refl)
  (SkipLeftInternal _ _ (lifecycleCannotBeRoot _ Refl)
  (SkipLeftInternal _ _ (lifecycleCannotBeRoot _ Refl)
  (SkipRightInternal _ _ (lifecycleCannotBeRoot _ Refl)
  (SkipRightInternal _ _ (lifecycleCannotBeRoot _ Refl)
  (SkipRightInternal _ _ (lifecycleCannotBeRoot _ Refl)
  (SkipRightInternal _ _ (lifecycleCannotBeRoot _ Refl) SameExternalOrchestrationEnd)))))))

||| Actual whole-input agreement, not equality guessed from external labels.
export
0 appendActivationsSameInputs : {0 first, left, right : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions first left} -> {0 canonical : Transitions first right} ->
  (0 before : SameExternalOrchestration (fst fixtureDictionaries) original canonical) ->
  (origExtra : LeafActivations left) -> (canonExtra : LeafActivations right) ->
  SameExternalOrchestration (fst fixtureDictionaries) (appendTransitions original (activationTrace origExtra))
    (appendTransitions canonical (activationTrace canonExtra))
appendActivationsSameInputs before origExtra canonExtra = sameExternalAppendSpike (fst fixtureDictionaries)
  before (activationsHaveSameInputs origExtra canonExtra)
