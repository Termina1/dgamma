module DGamma.CP5CanonicalTransientIndependent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalResetEffects
import DGamma.CP5CanonicalTransientBirthOrder
import DGamma.Metatheory
import DGamma.Unified
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
TransientEffects : Type
TransientEffects = EffectState Nat Bool (const Unit) Unit

private
0 emptyProvisionRows : (table : OwnedTable Bool (const Unit) emptySpec) -> bindings (ownedValues table) = []
emptyProvisionRows (MkOwnedTable (MkCoeffectContext [] _) _) = Refl
emptyProvisionRows (MkOwnedTable (MkCoeffectContext (Bind key _ :: _) _) sound) = void (uninhabited (sound key Here))

private
0 advanceWithRootFiber : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (actor : Nat) -> (second : Bool) ->
  TracksReset ne actor True (fiberAdvanceRuntimeEffectMap ne ke actor (transientRootFiber second))
advanceWithRootFiber ne ke actor False = resetTracksObservation ne actor _
  (\(MkEffectState ambient tables) => (_ ** (emptyProvisionRows (restrictOwnedPreservingOrder @{ke} emptySpec (tables actor)), Refl)))
advanceWithRootFiber ne ke actor True = resetTracksObservation ne actor _
  (\(MkEffectState ambient tables) => (_ ** (emptyProvisionRows (restrictOwnedPreservingOrder @{ke} emptySpec (tables actor)), Refl)))

private
0 advanceTracking : (packed : Bool) -> (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  (before, after : TransientState) -> (actor : Nat) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, after)) ->
  OccursIn (Fired {before} {afterState = after} ne ke (LAdvance actor) tag checked)
    (certifiedTrace (transientTape packed)) ->
  TracksReset ne actor True (advanceRuntimeEffectMap ne ke actor before)
advanceTracking packed ne ke before after actor tag checked occurs =
  case inspectTransientAdvance packed ne ke actor tag checked occurs of
    (ordinal ** stamp ** read) => \state => rewrite read in advanceWithRootFiber ne ke actor (equalNat ordinal 10) state

private
0 actualTracking : (packed : Bool) -> (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  (before, after : TransientState) -> (action : Action Nat Bool (const Unit) Unit Unit) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{ne} @{ke} action before = Just (tag, after)) ->
  OccursIn (Fired {before} {afterState = after} ne ke action tag checked) (certifiedTrace (transientTape packed)) ->
  (mode : Bool ** TracksReset ne (actionOwner action) mode (partialEffectMapFor ne ke action tag before))
actualTracking packed ne ke before after (OInsert n _ _) tag checked occurs = (True ** emptyResetTracks ne n)
actualTracking packed ne ke before after (ORemove n) tag checked occurs = (True ** emptyResetTracks ne n)
actualTracking packed ne ke before after (ORetire n) tag checked occurs = (False ** \input => (input ** (Refl, \_ => Refl)))
actualTracking packed ne ke before after (LBegin n) tag checked occurs = (False ** \input => (input ** (Refl, \_ => Refl)))
actualTracking packed ne ke before after (LDivert n) tag checked occurs = (False ** \input => (input ** (Refl, \_ => Refl)))
actualTracking packed ne ke before after (LLeave n) tag checked occurs = (False ** \input => (input ** (Refl, \_ => Refl)))
actualTracking packed ne ke before after (LUnload n) tag checked occurs =
  void (unloadAbsentAtOccurrence (Fired {before} {afterState = after} ne ke (LUnload n) tag checked)
    Refl (transientNoUnload packed n) occurs)
actualTracking packed ne ke before after (LAdvance n) LIterTag checked occurs =
  (True ** advanceTracking packed ne ke before after n LIterTag checked occurs)
actualTracking packed ne ke before after (LAdvance n) LFinishTag checked occurs =
  (True ** advanceTracking packed ne ke before after n LFinishTag checked occurs)
actualTracking packed ne ke before after (LAdvance n) LDivertTag checked occurs =
  (True ** advanceTracking packed ne ke before after n LDivertTag checked occurs)
actualTracking packed ne ke before after (LAdvance n) LRaiseTag checked occurs = (False ** \input => (input ** (Refl, \_ => Refl)))
actualTracking packed ne ke before after (LAdvance n) OInsertTag checked occurs = (False ** \input => (input ** (Refl, \_ => Refl)))
actualTracking packed ne ke before after (LAdvance n) ORetireTag checked occurs = (False ** \input => (input ** (Refl, \_ => Refl)))
actualTracking packed ne ke before after (LAdvance n) ORemoveTag checked occurs = (False ** \input => (input ** (Refl, \_ => Refl)))
actualTracking packed ne ke before after (LAdvance n) LBeginTag checked occurs = (False ** \input => (input ** (Refl, \_ => Refl)))
actualTracking packed ne ke before after (LAdvance n) LLeaveTag checked occurs = (False ** \input => (input ** (Refl, \_ => Refl)))
actualTracking packed ne ke before after (LAdvance n) LUnloadTag checked occurs = (False ** \input => (input ** (Refl, \_ => Refl)))

private
data ParentCallback : {deps : List Bool} -> {provision : CoeffectSpec Bool} ->
  StepEffect Bool (const Unit) Unit Unit deps provision -> Type where
  PlainParentYield : ParentCallback parentYield

private
data ParentProgram : {deps : List Bool} -> {provision : CoeffectSpec Bool} ->
  List (StepEffect Bool (const Unit) Unit Unit deps provision) -> Type where
  ParentProgramEnd : {deps : List Bool} -> {provision : CoeffectSpec Bool} -> ParentProgram {deps} {provision} []
  ParentProgramStep : {deps : List Bool} -> {provision : CoeffectSpec Bool} ->
    {step : StepEffect Bool (const Unit) Unit Unit deps provision} ->
    {later : List (StepEffect Bool (const Unit) Unit Unit deps provision)} ->
    ParentCallback step -> ParentProgram later -> ParentProgram (step :: later)

private
0 parentSuffixHead : {deps : List Bool} -> {provision : CoeffectSpec Bool} ->
  {all, rest : List (StepEffect Bool (const Unit) Unit Unit deps provision)} ->
  {head : StepEffect Bool (const Unit) Unit Unit deps provision} ->
  ReachableSuffix all (head :: rest) -> ParentProgram all -> ParentCallback head
parentSuffixHead SuffixHere (ParentProgramStep cb _) = cb
parentSuffixHead (SuffixLater suffix) (ParentProgramStep _ rest) = parentSuffixHead suffix rest

private
0 knownParentProgram : (second : Bool) ->
  (remaining : List (StepEffect Bool (const Unit) Unit Unit
    (dependencies (componentDependencies (fiberComponent (transientRootFiber second))))
    (componentProvisions (fiberComponent (transientRootFiber second))))) ->
  (accumulator : LocalState Bool (const Unit) Unit (componentProvisions (fiberComponent (transientRootFiber second))) ->
    LocalState Bool (const Unit) Unit (componentProvisions (fiberComponent (transientRootFiber second)))) ->
  (view : View Nat (dependencies (componentDependencies (fiberComponent (transientRootFiber second))))) ->
  fiberLifecycle (transientRootFiber second) = Reloading remaining accumulator view -> ParentProgram remaining
knownParentProgram False _ _ _ Refl = ParentProgramStep PlainParentYield (ParentProgramStep PlainParentYield ParentProgramEnd)
knownParentProgram True _ _ _ Refl = ParentProgramStep PlainParentYield ParentProgramEnd

private
0 ResetOutcome : (ne : DecEq Nat) -> (actor : Nat) ->
  (TransientEffects -> Maybe (IteratorStageOutcome Nat Bool (const Unit) Unit Unit)) -> Type
ResetOutcome ne actor invoke = (continuation : IteratorContinuation Bool (const Unit) Unit Unit **
  ((origin : TransientEffects) ->
    (next : TransientEffects ** inverse : PartialEffectMap Nat Bool (const Unit) Unit **
      (invoke origin = Just (IteratorYielded next inverse continuation),
       (wanted : Nat) -> bindings (effectTables next wanted) = resetRows ne True actor (bindings . effectTables origin) wanted,
       TracksReset ne actor True inverse))))

private
0 evaluateParentStage : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (actor : Nat) ->
  (fiber : Fiber Nat Bool (const Unit) Unit Unit) ->
  (view : View Nat (dependencies (componentDependencies (fiberComponent fiber)))) ->
  (step : StepEffect Bool (const Unit) Unit Unit
    (dependencies (componentDependencies (fiberComponent fiber))) (componentProvisions (fiberComponent fiber))) ->
  (rest : List (StepEffect Bool (const Unit) Unit Unit
    (dependencies (componentDependencies (fiberComponent fiber))) (componentProvisions (fiberComponent fiber)))) ->
  ParentCallback step -> ResetOutcome ne actor (iteratorStageOutcomeData ne ke actor fiber view step rest)
evaluateParentStage ne ke actor fiber@(MkFiber (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec [] _) _) _ _ _ _)
  EmptyView _ rest PlainParentYield = (MkIteratorContinuation rest ** output)
  where
    inverse : PartialEffectMap Nat Bool (const Unit) Unit
    inverse = yieldedInverseEffectMap ne ke actor emptySpec id

    0 tracks : TracksReset ne actor True inverse
    tracks = resetTracksObservation ne actor inverse
      (\(MkEffectState _ tables) => (_ ** (emptyProvisionRows (restrictOwnedPreservingOrder @{ke} emptySpec (tables actor)), Refl)))

    0 output : (origin : TransientEffects) ->
      (next : TransientEffects ** undo : PartialEffectMap Nat Bool (const Unit) Unit **
        (iteratorStageOutcomeData ne ke actor fiber EmptyView parentYield rest origin =
          Just (IteratorYielded next undo (MkIteratorContinuation rest)),
         (wanted : Nat) -> bindings (effectTables next wanted) = resetRows ne True actor (bindings . effectTables origin) wanted,
         TracksReset ne actor True undo))
    output (MkEffectState ambient tables) = ((_ ** inverse ** (Refl, rows, tracks)))
      where
        0 rows : (wanted : Nat) -> bindings (effectTables
          (setEffectTable @{ne} actor (ownedValues (restrictOwnedPreservingOrder @{ke} emptySpec (tables actor)))
            (MkEffectState ambient tables)) wanted) = resetRows ne True actor (bindings . tables) wanted
        rows wanted = certify (tracks (MkEffectState ambient tables))
          where
            0 certify : (result : (out : TransientEffects **
                (inverse (MkEffectState ambient tables) = Just out,
                (n : Nat) -> bindings (effectTables out n) = resetRows ne True actor (bindings . tables) n))) ->
              bindings (effectTables (setEffectTable @{ne} actor
                (ownedValues (restrictOwnedPreservingOrder @{ke} emptySpec (tables actor))) (MkEffectState ambient tables)) wanted) =
                  resetRows ne True actor (bindings . tables) wanted
            certify (_ ** (Refl, observed)) = observed wanted

private
0 iteratorTracking : (packed : Bool) -> {actor : Nat} ->
  (stage : IteratorStage Nat Bool Unit Unit (const Unit) actor (certifiedTrace (transientTape packed))) ->
  (ne : DecEq Nat ** ResetOutcome ne actor (iteratorStageOutcome stage))
iteratorTracking packed (StageFromAdvance ne ke actor tag checked occurs fiber found remaining accumulator view life step rest suffix) =
  case inspectTransientAdvance packed ne ke actor tag checked occurs of
    (ordinal ** stamp ** read) => case justInjective (trans (sym found) read) of
      Refl => (ne ** evaluateParentStage ne ke actor (transientAdvanceFiber stamp) view step rest
        (parentSuffixHead suffix (knownParentProgram (equalNat ordinal 10) remaining accumulator view life)))

private
0 forwardFromYield : {first, end : TransientState} -> {tape : Transitions first end} -> {actor : Nat} ->
  (stage : IteratorStage Nat Bool Unit Unit (const Unit) actor tape) ->
  (origin, after : TransientEffects) -> (inverse : PartialEffectMap Nat Bool (const Unit) Unit) ->
  (continuation : IteratorContinuation Bool (const Unit) Unit Unit) ->
  iteratorStageOutcome stage origin = Just (IteratorYielded after inverse continuation) ->
  traceGeneratorMap (IteratorForwardGenerator stage) origin = Just after
forwardFromYield (StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ fired = rewrite fired in Refl

private
0 inverseFromYield : {first, end : TransientState} -> {tape : Transitions first end} -> {actor : Nat} ->
  (stage : IteratorStage Nat Bool Unit Unit (const Unit) actor tape) ->
  (origin, after, appliedAt : TransientEffects) -> (inverse : PartialEffectMap Nat Bool (const Unit) Unit) ->
  (continuation : IteratorContinuation Bool (const Unit) Unit Unit) ->
  iteratorStageOutcome stage origin = Just (IteratorYielded after inverse continuation) ->
  traceGeneratorMap (IteratorYieldedGenerator stage origin) appliedAt = inverse appliedAt
inverseFromYield (StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ fired = rewrite fired in Refl

private
0 generatorTracking : (packed : Bool) -> {actor : Nat} ->
  (gen : TraceEffectGenerator Nat Bool Unit Unit (const Unit) actor (certifiedTrace (transientTape packed))) ->
  (mode : Bool ** TracksReset transientNames actor mode (traceGeneratorMap gen))
generatorTracking packed (ActualForwardGenerator before after ne ke action tag checked occurs matches) =
  case actualTracking packed ne ke before after action tag checked occurs of
    (mode ** tracks) => (mode ** replace {p = \n => TracksReset transientNames n mode (partialEffectMapFor ne ke action tag before)}
      matches (rebaseResetTracking ne transientNames (actionOwner action) mode (partialEffectMapFor ne ke action tag before) tracks))
generatorTracking packed {actor} (IteratorForwardGenerator stage) = case iteratorTracking packed stage of
  (ne ** continuation ** read) => (True ** rebaseResetTracking ne transientNames actor True
    (traceGeneratorMap (IteratorForwardGenerator stage)) (\state => case read state of
      (after ** inverse ** (ran, rows, _)) => (after ** (forwardFromYield stage state after inverse continuation ran, rows))))
generatorTracking packed {actor} (IteratorYieldedGenerator stage foundAt) = case iteratorTracking packed stage of
  (ne ** continuation ** read) => case read foundAt of
    (after ** inverse ** (ran, _, tracks)) => (True ** rebaseResetTracking ne transientNames actor True
      (traceGeneratorMap (IteratorYieldedGenerator stage foundAt)) (\state => case tracks state of
        (end ** (undone, rows)) => (end ** (trans (inverseFromYield stage foundAt after state inverse continuation ran) undone, rows))))

private
0 transformationTracking : (packed : Bool) -> {actor : Nat} ->
  (transform : TraceEffectTransformation Nat Bool Unit Unit (const Unit) actor (certifiedTrace (transientTape packed))) ->
  (mode : Bool ** TracksReset transientNames actor mode (runTraceEffectTransformation transform))
transformationTracking packed TraceIdentity = (False ** \input => (input ** (Refl, \_ => Refl)))
transformationTracking packed (TraceGenerator gen) = generatorTracking packed gen
transformationTracking packed {actor} (TraceCompose left right) = case transformationTracking packed left of
  (a ** tracksLeft) => case transformationTracking packed right of
    (b ** tracksRight) => (a || b ** composeResetTracking transientNames actor a b
      (runTraceEffectTransformation left) (runTraceEffectTransformation right) tracksLeft tracksRight)

private
0 transientStageStable : (packed : Bool) -> {actor : Nat} ->
  (stage : IteratorStage Nat Bool Unit Unit (const Unit) actor (certifiedTrace (transientTape packed))) ->
  (foreign : PartialEffectMap Nat Bool (const Unit) Unit) -> (origin, moved : TransientEffects) ->
  foreign origin = Just moved -> IteratorOutcomeStableUnder transientKeys stage foreign origin
transientStageStable packed {actor} stage foreign origin moved transformed = rewrite transformed in
  case iteratorTracking packed stage of
    (ne ** continuation ** read) => case read moved of
      (leftAfter ** leftUndo ** (leftYield, _, leftTrack)) => case read origin of
        (rightAfter ** rightUndo ** (rightYield, _, rightTrack)) =>
          rewrite leftYield in rewrite rightYield in IteratorSuccessfulYieldsAgree Refl
            (sameResetTracking ne transientKeys actor True leftUndo rightUndo leftTrack rightTrack)

||| The physical declaration guard is not an effect-monad artifact. On both
||| tapes the complete native equation-54 monoids commute at arbitrary input
||| tables: their maps only keep or clear the acting fiber's table, and every
||| reachable actual yield has a fixed continuation and reset inverse.
export
0 transientIndependent : (packed : Bool) ->
  TraceIndependent Nat Bool Unit Unit (const Unit) transientKeys (certifiedTrace (transientTape packed))
transientIndependent packed = MkTraceIndependent
  (\a, b, _, left, right => case transformationTracking packed left of
    (modeL ** tracksL) => case transformationTracking packed right of
      (modeR ** tracksR) => resetTrackingCommutes transientNames transientKeys a b modeL modeR
        (runTraceEffectTransformation left) (runTraceEffectTransformation right) tracksL tracksR)
  (\_, _, _, stage, other, origin => case transformationTracking packed other of
    (_ ** tracks) => case tracks origin of
      (moved ** (ran, _)) => transientStageStable packed stage (runTraceEffectTransformation other) origin moved ran)
