module DGamma.CP5O20ProgramRoleWordSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP5O19AttachedPairsSpike
import DGamma.CP5O20OwnCutSafetySpike
import DGamma.CP4ProgressPotential
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5O20CanonicalActionCompletenessSpike
import DGamma.CP5O19AdvanceObservationSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O20NativeAdvanceAttachmentSpike
import DGamma.CP5O20SingleRoleAdvanceExtractionSpike
import DGamma.CP5O20PairedAdvanceSpike
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Expected successful remaining activation tags for a finite program.
||| Empty and singleton programs finish on one Advance; longer programs emit
||| Iter until their final Finish. This function alone does not certify a run.
public export
o20ProgramRoleWord : {step : Type} -> List step -> List RuleTag
o20ProgramRoleWord [] = [LFinishTag]
o20ProgramRoleWord [current] = [LFinishTag]
o20ProgramRoleWord (current :: next :: later) = LIterTag :: o20ProgramRoleWord (next :: later)

||| Executable per-fiber successful-activation remainder. Inactive includes
||| its next Begin, Reloading includes its remaining Advances, and all other
||| phases/absence give the empty word. Applicability is not asserted by this
||| observer (in particular an inactive failure need not admit Begin).
public export
o20FiberRoleRemainder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  Maybe (Fiber name key value world error) -> List RuleTag
o20FiberRoleRemainder Nothing = []
o20FiberRoleRemainder (Just (MkFiber component parent retiredFlag table (Inactive outcome))) =
  LBeginTag :: o20ProgramRoleWord (componentProgram component)
o20FiberRoleRemainder (Just (MkFiber component parent retiredFlag table (Reloading remaining accumulator view))) =
  o20ProgramRoleWord remaining
o20FiberRoleRemainder (Just (MkFiber component parent retiredFlag table (Active accumulator view))) = []
o20FiberRoleRemainder (Just (MkFiber component parent retiredFlag table (Unloading accumulator view outcome))) = []

||| An observed ACTUAL Begin consumes exactly the head Begin of its fiber's
||| remainder. The after lookup is produced by native replacement and the
||| observation's own endpoint equation, not an assumed target lookup.
export
0 o20ObservedBeginRoleConsumption :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) ->
  O20BeginObservation name key world error value nameEq keyEq actor before afterState ->
  (o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry before)) =
   LBeginTag :: o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry afterState)))
o20ObservedBeginRoleConsumption nameEq keyEq actor before afterState
  (MkO20BeginObservation component parent table view found resolved afterExact) =
    rewrite sym afterExact in
    rewrite lookupReplacedFiber @{nameEq} actor
      (MkFiber component parent False table (Inactive Nothing))
      (MkFiber component parent False table (Reloading (componentProgram component) id view))
      (registry before) found in
    rewrite found in Refl

||| Evaluator determinism attaches the SAME observed successful Advance to
||| BOTH its actual tag and actual endpoint. No reconstructed-state equality
||| or caller tag equation is input; native source/callback observations own it.
export
0 o20ActualAdvanceObservedResult :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (ambient : world) -> (fibers : Registry name key value world error) ->
  (afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (component : Component key value world error) -> (parent : Parent name) -> (retiredFlag : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (older : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor fibers = Just (MkFiber component parent retiredFlag table (Reloading (step :: rest) older view))) ->
  (targetFiber {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (MkFiber component parent retiredFlag table (Reloading (step :: rest) older view)) fibers = Just view) ->
  (checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient fibers) = Just (tag, afterState)) ->
  (observed : O20NativeStepValues name key world error value nameEq keyEq (MkSystemState ambient fibers) component table step view) ->
  ((tag, afterState) = ((case rest of [] => LFinishTag; _ :: _ => LIterTag),
    MkSystemState (localWorld (stepObservedAfter (nativeCallback observed)))
    (replaceBinding @{nameEq} actor
      (MkFiber component parent retiredFlag (localTable (stepObservedAfter (nativeCallback observed)))
        (o20SuccessfulAdvanceLifecycle {name} {key} {value} {world} {error} rest
          (pushLocalUndo {key} {value} {world} @{keyEq} (componentProvisions component) older (stepObservedUndo (nativeCallback observed))) view)) fibers)))
o20ActualAdvanceObservedResult nameEq keyEq actor ambient fibers afterState tag component parent retiredFlag table step rest older view
  found target checked (MkO20NativeStepValues capability resolved callback) =
    justInjective (trans
      (sym (checkedActionProjects nameEq keyEq (LAdvance actor) (MkSystemState ambient fibers) afterState tag checked))
      (o20ObservedAdvanceRawEquation nameEq keyEq actor ambient fibers component parent retiredFlag table step rest older view
        capability (stepObservedAfter callback) (stepObservedUndo callback) found target resolved (stepObservedRan callback)))

||| Every observed successful NONEMPTY native Advance consumes exactly its
||| actual head role. Both tag and target come from one evaluator equation;
||| the actual target lookup is proved by replacement. No successor role
||| equation or lookup is supplied. Empty-program Finish is separate.
export
0 o20ObservedAdvanceRoleConsumption :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (ambient : world) -> (fibers : Registry name key value world error) ->
  (afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (component : Component key value world error) -> (parent : Parent name) -> (retiredFlag : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (older : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor fibers = Just (MkFiber component parent retiredFlag table (Reloading (step :: rest) older view))) ->
  (targetFiber {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (MkFiber component parent retiredFlag table (Reloading (step :: rest) older view)) fibers = Just view) ->
  (checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient fibers) = Just (tag, afterState)) ->
  (observed : O20NativeStepValues name key world error value nameEq keyEq (MkSystemState ambient fibers) component table step view) ->
  (o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor fibers) =
   tag :: o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry afterState)))
o20ObservedAdvanceRoleConsumption nameEq keyEq actor ambient fibers afterState tag component parent retiredFlag table step [] older view found target checked observed =
    rewrite cong fst (o20ActualAdvanceObservedResult nameEq keyEq actor ambient fibers afterState tag component parent retiredFlag table step [] older view found target checked observed) in
    rewrite cong snd (o20ActualAdvanceObservedResult nameEq keyEq actor ambient fibers afterState tag component parent retiredFlag table step [] older view found target checked observed) in
    rewrite lookupReplacedFiber @{nameEq} actor
      (MkFiber component parent retiredFlag table (Reloading (step :: []) older view))
      (MkFiber component parent retiredFlag (localTable (stepObservedAfter (nativeCallback observed)))
        (o20SuccessfulAdvanceLifecycle []
          (pushLocalUndo @{keyEq} (componentProvisions component) older (stepObservedUndo (nativeCallback observed))) view)) fibers found in
    rewrite found in Refl
o20ObservedAdvanceRoleConsumption nameEq keyEq actor ambient fibers afterState tag component parent retiredFlag table step (next :: more) older view found target checked observed =
    rewrite cong fst (o20ActualAdvanceObservedResult nameEq keyEq actor ambient fibers afterState tag component parent retiredFlag table step (next :: more) older view found target checked observed) in
    rewrite cong snd (o20ActualAdvanceObservedResult nameEq keyEq actor ambient fibers afterState tag component parent retiredFlag table step (next :: more) older view found target checked observed) in
    rewrite lookupReplacedFiber @{nameEq} actor
      (MkFiber component parent retiredFlag table (Reloading (step :: (next :: more)) older view))
      (MkFiber component parent retiredFlag (localTable (stepObservedAfter (nativeCallback observed)))
        (o20SuccessfulAdvanceLifecycle (next :: more)
          (pushLocalUndo @{keyEq} (componentProvisions component) older (stepObservedUndo (nativeCallback observed))) view)) fibers found in
    rewrite found in Refl

||| At the actual Iter source packet, produce capability/callback values and
||| the exact role consumption. Only the one Iter constructor is eliminated;
||| no caller success value, shared program or successor lookup is required.
export
0 o20IterRoleAtSource :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) ->
  (checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (LAdvance actor) before = Just (LIterTag, afterState)) ->
  PaperAdvanceSource name key world error value nameEq keyEq actor LIterTag before ->
  (o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry before)) =
   LIterTag :: o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry afterState)))
o20IterRoleAtSource nameEq keyEq actor _ afterState checked
  (AdvanceSourceIter {ambient} {fibers} {component} {parent} {retiredFlag} {table}
    {step} {next} {more} {accumulator} {view} Refl found target) =
    o20ObservedAdvanceRoleConsumption nameEq keyEq actor ambient fibers afterState LIterTag
      component parent retiredFlag table step (next :: more) accumulator view found target checked
      (o20IterNativeValues nameEq keyEq actor (MkSystemState ambient fibers) afterState
        component parent retiredFlag table step next more accumulator view found checked)

||| Empty-program Finish consumes its single Finish role. Its actual target
||| is attached by native evaluator determinism, and its actual lookup comes
||| from replacement. There is no callback in this branch.
export
0 o20EmptyFinishRoleConsumption :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (ambient : world) -> (fibers : Registry name key value world error) ->
  (afterState : SystemState name key value world error) ->
  (component : Component key value world error) -> (parent : Parent name) ->
  (retiredFlag : Bool) -> (table : OwnedTable key value (componentProvisions component)) ->
  (older : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor fibers =
    Just (MkFiber component parent retiredFlag table (Reloading [] older view))) ->
  (targetFiber {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (MkFiber component parent retiredFlag table (Reloading [] older view)) fibers = Just view) ->
  (checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (LAdvance actor) (MkSystemState ambient fibers) = Just (LFinishTag, afterState)) ->
  (o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor fibers) =
   LFinishTag :: o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry afterState)))
o20EmptyFinishRoleConsumption nameEq keyEq actor ambient fibers afterState
  component parent retiredFlag table older view found target checked =
    rewrite cong snd (justInjective (trans
      (sym (checkedActionProjects nameEq keyEq (LAdvance actor)
        (MkSystemState ambient fibers) afterState LFinishTag checked))
      (the (applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient fibers) =
        Just (LFinishTag, MkSystemState ambient (replaceBinding @{nameEq} actor
          (MkFiber component parent retiredFlag table (Active older view)) fibers)))
        (rewrite found in rewrite target in
          rewrite trans (viewEqSameNameList nameEq view view)
            (sameNameListReflexive nameEq (DGamma.Calculus.viewProviders view)) in Refl)))) in
    rewrite lookupReplacedFiber @{nameEq} actor
      (MkFiber component parent retiredFlag table (Reloading [] older view))
      (MkFiber component parent retiredFlag table (Active older view)) fibers found in
    rewrite found in Refl

||| The two actual Finish source constructors each consume exactly Finish.
||| Empty has no callback; singleton produces its own native success values.
||| This is single-role source elimination, not an Either callback adapter.
export
0 o20FinishRoleAtSource :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) ->
  (checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (LAdvance actor) before = Just (LFinishTag, afterState)) ->
  PaperAdvanceSource name key world error value nameEq keyEq actor LFinishTag before ->
  (o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry before)) =
   LFinishTag :: o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry afterState)))
o20FinishRoleAtSource nameEq keyEq actor _ afterState checked
  (AdvanceSourceFinishEmpty {ambient} {fibers} {component} {parent} {retiredFlag} {table}
    {accumulator} {view} Refl found target) =
    o20EmptyFinishRoleConsumption nameEq keyEq actor ambient fibers afterState
      component parent retiredFlag table accumulator view found target checked
o20FinishRoleAtSource nameEq keyEq actor _ afterState checked
  (AdvanceSourceFinishOne {ambient} {fibers} {component} {parent} {retiredFlag} {table}
    {step} {accumulator} {view} Refl found target) =
    o20ObservedAdvanceRoleConsumption nameEq keyEq actor ambient fibers afterState LFinishTag
      component parent retiredFlag table step [] accumulator view found target checked
      (o20FinishOneNativeValues nameEq keyEq actor (MkSystemState ambient fibers) afterState
        component parent retiredFlag table step accumulator view found checked)

||| EVERY actual paper activation consumes its own native tag from the
||| owner's remainder. Native source and callback observations are produced
||| internally; neither a pre-cut relation nor successor word is assumed.
export
0 o20ActualPaperRoleConsumption :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, afterState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : (checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    action before = Just (tag, afterState))) ->
  PaperActivationStep (Fired {name} {key} {value} {world} {error}
    {before} {afterState} nameEq keyEq action tag checked) ->
  (o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} (actionOwner action) (registry before)) =
   tag :: o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} (actionOwner action) (registry afterState)))
o20ActualPaperRoleConsumption {name} {key} {value} {world} {error}
  nameEq keyEq before afterState action tag checked
  (PaperBeginStep {actor} actionExact tagExact) =
    replace {p = \selected => (o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry before)) = tag :: o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry afterState)))}
      (sym (cong actionOwner actionExact))
      (replace {p = \observedTag => (o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry before)) = observedTag :: o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry afterState)))}
        (sym tagExact)
        (o20ObservedBeginRoleConsumption nameEq keyEq actor before afterState
        (o20ObserveActualBegin nameEq keyEq actor before afterState (MkBeginStep (trans (sym (cong (\observedAction => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} observedAction before) actionExact))
          (trans checked (cong (\observedTag => Just (observedTag, afterState)) tagExact)))))))

o20ActualPaperRoleConsumption {name} {key} {value} {world} {error}
  nameEq keyEq before afterState action tag checked
  (PaperIterStep {actor} actionExact tagExact) =
    replace {p = \selected => (o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry before)) = tag :: o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry afterState)))}
      (sym (cong actionOwner actionExact))
      (replace {p = \observedTag => (o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry before)) = observedTag :: o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry afterState)))}
        (sym tagExact)
        (o20IterRoleAtSource nameEq keyEq actor before afterState (trans (sym (cong (\observedAction => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} observedAction before) actionExact))
          (trans checked (cong (\observedTag => Just (observedTag, afterState)) tagExact)))
        (paperAdvanceSource nameEq keyEq actor LIterTag
          (checkedActionProjects nameEq keyEq (LAdvance actor) before afterState LIterTag (trans (sym (cong (\observedAction => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} observedAction before) actionExact))
          (trans checked (cong (\observedTag => Just (observedTag, afterState)) tagExact)))) (Left Refl))))

o20ActualPaperRoleConsumption {name} {key} {value} {world} {error}
  nameEq keyEq before afterState action tag checked
  (PaperFinishStep {actor} actionExact tagExact) =
    replace {p = \selected => (o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry before)) = tag :: o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry afterState)))}
      (sym (cong actionOwner actionExact))
      (replace {p = \observedTag => (o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry before)) = observedTag :: o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry afterState)))}
        (sym tagExact)
        (o20FinishRoleAtSource nameEq keyEq actor before afterState (trans (sym (cong (\observedAction => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} observedAction before) actionExact))
          (trans checked (cong (\observedTag => Just (observedTag, afterState)) tagExact)))
        (paperAdvanceSource nameEq keyEq actor LFinishTag
          (checkedActionProjects nameEq keyEq (LAdvance actor) before afterState LFinishTag (trans (sym (cong (\observedAction => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} observedAction before) actionExact))
          (trans checked (cong (\observedTag => Just (observedTag, afterState)) tagExact)))) (Right Refl))))

0 o20AttachedHeadRoleWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {selected : name} ->
  {coreStart, coreEnd, before, afterState : SystemState name key value world error} ->
  {core : Transitions coreStart coreEnd} ->
  (step : Transition before afterState) ->
  O19AttachedEdge name key world error value nameEq selected core step -> List RuleTag
o20AttachedHeadRoleWord step (AttachedLifecycle lifecycle owner) = [transitionTag step]
o20AttachedHeadRoleWord _ _ = []

0 o20AttachedRoleWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {selected : name} ->
  {coreStart, coreEnd, first, finalState : SystemState name key value world error} ->
  {core : Transitions coreStart coreEnd} -> {trace : Transitions first finalState} ->
  O19AttachedScan name key world error value nameEq selected core trace -> List RuleTag
o20AttachedRoleWord AttachedScanEnd = []
o20AttachedRoleWord (AttachedScanStep step rest edge later) =
  o20AttachedHeadRoleWord step edge ++ o20AttachedRoleWord later

0 o20ObservedRoleWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {selected : name} ->
  {first, finalState : SystemState name key value world error} ->
  {trace : Transitions first finalState} ->
  O19AttachedBody name key world error value nameEq selected trace -> List RuleTag
o20ObservedRoleWord (ObservedCoreBody core scan) = o20AttachedRoleWord scan
o20ObservedRoleWord (ObservedBundledBody core bundle scan) = o20AttachedRoleWord scan

||| Native lifecycle-tag projection of the complete production body. Neither
||| yielded registrations, control steps nor attached root orchestration are
||| lifecycle roles; all still remain in the native trace.
public export
0 o20ActorLifecycleRoleWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {selected : name} ->
  {first, finalState : SystemState name key value world error} ->
  {trace : Transitions first finalState} ->
  ActorLifecycleOnly nameEq selected trace -> List RuleTag
o20ActorLifecycleRoleWord {nameEq} {selected} {trace} only =
  o20ObservedRoleWord (o19ObserveAttachedBody nameEq selected trace only)

||| Native orchestration role evidence determines the primitive lifecycle
||| discriminator. No action/tag equality is eliminated in the patterns.
export
0 o20OrchestrationRoleNonLifecycle :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  {step : Transition before afterState} ->
  PaperOrchestrationStep step ->
  (isLifecycleAction (transitionAction step) = False)
o20OrchestrationRoleNonLifecycle (PaperInsertStep exact) =
  trans (cong isLifecycleAction exact) Refl
o20OrchestrationRoleNonLifecycle (PaperRetireStep exact) =
  trans (cong isLifecycleAction exact) Refl
o20OrchestrationRoleNonLifecycle (PaperRemoveStep exact) =
  trans (cong isLifecycleAction exact) Refl

||| Consume one whole-word canonical role at a lifecycle node. This theorem
||| returns only the role-remainder equation, NOT a callback-domain adapter.
||| The orchestration branch contradicts the node's own lifecycle equation.
export
0 o20CanonicalLifecycleRoleConsumption :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, afterState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : (checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    action before = Just (tag, afterState))) ->
  Either
    (PaperActivationStep (Fired {name} {key} {value} {world} {error} {before} {afterState} nameEq keyEq action tag checked))
    (PaperOrchestrationStep (Fired {name} {key} {value} {world} {error} {before} {afterState} nameEq keyEq action tag checked)) ->
  (isLifecycleAction action = True) ->
  (o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} (actionOwner action) (registry before)) =
   tag :: o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} (actionOwner action) (registry afterState)))
o20CanonicalLifecycleRoleConsumption nameEq keyEq before afterState action tag checked (Left paperRole) lifecycle =
  o20ActualPaperRoleConsumption nameEq keyEq before afterState action tag checked paperRole
o20CanonicalLifecycleRoleConsumption nameEq keyEq before afterState action tag checked (Right orchestrationRole) lifecycle =
  absurd (trans (sym (o20OrchestrationRoleNonLifecycle orchestrationRole)) lifecycle)

||| An ACTUAL Insert preserves every already-present fiber's role remainder.
||| Freshness produces distinctness internally, then the native local-update
||| frame produces the target lookup. The insertion is a genuine edge.
export
0 o20InsertPreservesPresentRole :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected, child : name) ->
  (parent : Parent name) -> (component : Component key value world error) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (OInsert child parent component) before = Just (tag, afterState)) ->
  (fiber : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry before) = Just fiber) ->
  (o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry before)) =
   o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry afterState)))
o20InsertPreservesPresentRole {name} {key} {value} {world} {error}
  nameEq keyEq selected child parent component (MkSystemState ambient fibers) afterState tag checked fiber found =
    sym (cong o20FiberRoleRemainder
      (systemLocalUpdateForeign nameEq selected child
        (\same => nothingIsNotJust (trans
          (sym (foreignInsertViewAbsent (foreignInsertPlanView nameEq keyEq child parent component ambient fibers tag afterState
            (checkedActionProjects nameEq keyEq (OInsert child parent component) (MkSystemState ambient fibers) afterState tag checked))))
          (trans (cong (\actor => lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor fibers) (sym same)) found)))
        (MkSystemState ambient fibers) afterState
        (applyActionLocalUpdate nameEq keyEq (OInsert child parent component)
          (MkSystemState ambient fibers) afterState tag
          (checkedActionProjects nameEq keyEq (OInsert child parent component) (MkSystemState ambient fibers) afterState tag checked))))

0 o20BodyInsertRoleFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected, child : name) ->
  (parent : Parent name) -> (component : Component key value world error) ->
  (before, afterState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    action before = Just (tag, afterState)) ->
  (action = OInsert child parent component) ->
  (installedAt {name} {key} {value} {world} {error} @{nameEq} selected before = True) ->
  (o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry before)) =
   o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry afterState)))
o20BodyInsertRoleFrame {name} {key} {value} {world} {error}
  nameEq keyEq selected child parent component before afterState action tag checked inserted installed =
    o20InsertPreservesPresentRole nameEq keyEq selected child parent component before afterState tag
      (trans (sym (cong (\observedAction => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} observedAction before) inserted)) checked)
      (presentFiber (o20InstalledEndPresentLookup nameEq keyEq selected
        (the (Transitions before before) NoTransitions) (InstalledEnd installed)))
      (presentFound (o20InstalledEndPresentLookup nameEq keyEq selected
        (the (Transitions before before) NoTransitions) (InstalledEnd installed)))

||| A native actor-body yielded insertion leaves that installed actor's
||| remainder unchanged. Source presence, child distinctness and the frame
||| are all produced; no target lookup or role equation enters as a premise.
export
0 o20YieldedInsertRoleFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected, child : name) ->
  (component : Component key value world error) ->
  (before, afterState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    action before = Just (tag, afterState)) ->
  (action = OInsert child (ChildOf selected) component) ->
  (installedAt {name} {key} {value} {world} {error} @{nameEq} selected before = True) ->
  (o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry before)) =
   o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry afterState)))
o20YieldedInsertRoleFrame nameEq keyEq selected child =
  o20BodyInsertRoleFrame nameEq keyEq selected child (ChildOf selected)

0 o20RoleIgnoresRetirement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (fiber : Fiber name key value world error) ->
  o20FiberRoleRemainder (Just fiber) = o20FiberRoleRemainder (Just (retireFiber fiber))
o20RoleIgnoresRetirement (MkFiber component parent retired table (Inactive outcome)) = Refl
o20RoleIgnoresRetirement (MkFiber component parent retired table (Reloading rest accumulator view)) = Refl
o20RoleIgnoresRetirement (MkFiber component parent retired table (Active accumulator view)) = Refl
o20RoleIgnoresRetirement (MkFiber component parent retired table (Unloading accumulator view outcome)) = Refl

0 o20RetireKeepsRole :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected, actor : name) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (ORetire actor) before = Just (tag, afterState)) ->
  o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry before)) =
  o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry afterState))
o20RetireKeepsRole {name} {key} {world} {error} {value} nameEq keyEq selected actor (MkSystemState ambient source) afterState tag checked =
  case decEq @{nameEq} selected actor of
    Yes same => case retireSuccessView nameEq keyEq actor ambient source tag afterState
      (checkedActionProjects nameEq keyEq (ORetire actor) (MkSystemState ambient source) afterState tag checked) of
        MkRetireSuccessView old found =>
          replace {p = \wanted =>
            o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} wanted source) =
            o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} wanted
              (replaceBinding @{nameEq} actor (retireFiber old) source))} (sym same)
            (trans (cong o20FiberRoleRemainder found)
              (trans (o20RoleIgnoresRetirement old)
                (sym (cong o20FiberRoleRemainder (lookupReplacedFiber @{nameEq} actor old (retireFiber old) source found)))))
    No different => sym (cong o20FiberRoleRemainder
      (systemLocalUpdateForeign nameEq selected actor different (MkSystemState ambient source) afterState
        (applyActionLocalUpdate nameEq keyEq (ORetire actor) (MkSystemState ambient source) afterState tag
          (checkedActionProjects nameEq keyEq (ORetire actor) (MkSystemState ambient source) afterState tag checked))))

0 o20InactiveNotInstalled :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {deps : List key} -> {provision : CoeffectSpec key} ->
  (life : Lifecycle key value world error name deps provision) ->
  isInactive life = True -> installed life = True -> Void
o20InactiveNotInstalled (Inactive outcome) inactive present = absurd present
o20InactiveNotInstalled (Reloading rest accumulator view) inactive present = absurd inactive
o20InactiveNotInstalled (Active accumulator view) inactive present = absurd inactive
o20InactiveNotInstalled (Unloading accumulator view outcome) inactive present = absurd inactive

0 o20RemovalNeedsInactive : (flag, inactive, children : Bool) ->
  flag && inactive && not children = True -> inactive = True
o20RemovalNeedsInactive False inactive children guard = void (absurd guard)
o20RemovalNeedsInactive True False children guard = void (absurd guard)
o20RemovalNeedsInactive True True children guard = Refl

0 o20RemoveKeepsInstalledRole :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected, actor : name) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (ORemove actor) before = Just (tag, afterState)) ->
  (installedAt {name} {key} {value} {world} {error} @{nameEq} selected before = True) ->
  o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry before)) =
  o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry afterState))
o20RemoveKeepsInstalledRole {name} {key} {world} {error} {value} nameEq keyEq selected actor (MkSystemState ambient source) afterState tag checked present =
  case decEq @{nameEq} selected actor of
    Yes same => case removeSuccessView nameEq keyEq actor ambient source tag afterState
      (checkedActionProjects nameEq keyEq (ORemove actor) (MkSystemState ambient source) afterState tag checked) of
        MkRemoveSuccessView old found removable noChild =>
          void (o20InactiveNotInstalled (fiberLifecycle old)
            (o20RemovalNeedsInactive (retired old) (isInactive (fiberLifecycle old))
              (hasChild {name} {key} {value} {world} {error} @{nameEq} actor source) removable)
            (trans (sym (installedAtFound nameEq actor (MkSystemState ambient source) old found))
              (trans (cong (\wanted => installedAt {name} {key} {value} {world} {error} @{nameEq} wanted (MkSystemState ambient source)) (sym same)) present)))
    No different => sym (cong o20FiberRoleRemainder
      (systemLocalUpdateForeign nameEq selected actor different (MkSystemState ambient source) afterState
        (applyActionLocalUpdate nameEq keyEq (ORemove actor) (MkSystemState ambient source) afterState tag
          (checkedActionProjects nameEq keyEq (ORemove actor) (MkSystemState ambient source) afterState tag checked))))

0 o20AttachedHeadRoleConsumption :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {coreStart, coreEnd, before, afterState : SystemState name key value world error} ->
  {core : Transitions coreStart coreEnd} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (edge : O19AttachedEdge name key world error value nameEq selected core (Fired {name} {key} {value} {world} {error} {before} {afterState} nameEq keyEq action tag checked)) ->
  Either (PaperActivationStep (Fired {name} {key} {value} {world} {error} {before} {afterState} nameEq keyEq action tag checked))
    (PaperOrchestrationStep (Fired {name} {key} {value} {world} {error} {before} {afterState} nameEq keyEq action tag checked)) ->
  installedAt {name} {key} {value} {world} {error} @{nameEq} selected before = True ->
  (o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry before)) =
   o20AttachedHeadRoleWord (Fired {name} {key} {value} {world} {error} {before} {afterState} nameEq keyEq action tag checked) edge ++
     o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry afterState)))
o20AttachedHeadRoleConsumption {name} {key} {world} {error} {value} nameEq keyEq selected {before} {afterState}
  action tag checked (AttachedLifecycle lifecycle owner) role installed =
    replace {p = \actor =>
      (o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry before)) =
       tag :: o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry afterState)))}
      (trans (sym (o19TransitionActorOwner (Fired {name} {key} {value} {world} {error}
        {before} {afterState} nameEq keyEq action tag checked))) owner)
      (o20CanonicalLifecycleRoleConsumption nameEq keyEq before afterState action tag checked role lifecycle)
o20AttachedHeadRoleConsumption nameEq keyEq selected {before} {afterState} action tag checked
  (AttachedChildInsert child component inserted) role installed =
    o20YieldedInsertRoleFrame nameEq keyEq selected child component before afterState action tag checked inserted installed
o20AttachedHeadRoleConsumption nameEq keyEq selected {before} {afterState} action tag checked
  (AttachedRootInsert root component prior inserted forced) role installed =
    o20BodyInsertRoleFrame nameEq keyEq selected root Root component before afterState action tag checked inserted installed
o20AttachedHeadRoleConsumption {name} {key} {world} {error} {value} nameEq keyEq selected {before} {afterState} action tag checked
  (AttachedChildRetire controlled fiber found owned exact) role installed =
    o20RetireKeepsRole nameEq keyEq selected controlled before afterState tag
      (replace {p = \action => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} action before = Just (tag, afterState)} exact checked)
o20AttachedHeadRoleConsumption {name} {key} {world} {error} {value} nameEq keyEq selected {before} {afterState} action tag checked
  (AttachedChildRemove controlled fiber found owned exact) role installed =
    o20RemoveKeepsInstalledRole nameEq keyEq selected controlled before afterState tag
      (replace {p = \action => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} action before = Just (tag, afterState)} exact checked) installed
o20AttachedHeadRoleConsumption {name} {key} {world} {error} {value} nameEq keyEq selected {before} {afterState} action tag checked
  (AttachedRootRetire controlled fiber prior bundled found owned exact) role installed =
    o20RetireKeepsRole nameEq keyEq selected controlled before afterState tag
      (replace {p = \action => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} action before = Just (tag, afterState)} exact checked)
o20AttachedHeadRoleConsumption {name} {key} {world} {error} {value} nameEq keyEq selected {before} {afterState} action tag checked
  (AttachedRootRemove controlled fiber prior bundled found owned exact) role installed =
    o20RemoveKeepsInstalledRole nameEq keyEq selected controlled before afterState tag
      (replace {p = \action => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} action before = Just (tag, afterState)} exact checked) installed

0 o20AttachedRoleWordInvariant :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {coreStart, coreEnd, first, finalState : SystemState name key value world error} ->
  {core : Transitions coreStart coreEnd} ->
  (trace : Transitions first finalState) ->
  (scan : O19AttachedScan name key world error value nameEq selected core trace) ->
  O20CanonicalTraceRoles trace ->
  InstalledTrace name key world error value nameEq keyEq selected trace ->
  (o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry first)) =
   o20AttachedRoleWord scan ++
     o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry finalState)))
o20AttachedRoleWordInvariant nameEq keyEq selected _ AttachedScanEnd O20RolesEnd (InstalledEnd installed) = Refl
o20AttachedRoleWordInvariant {name} {key} {world} {error} {value} {first} {finalState}
  nameEq keyEq selected _ (AttachedScanStep _ _ edge later) (O20RolesStep role roleLater)
  (InstalledStep {middle} action tag checked rest installed installedLater) =
    trans (o20AttachedHeadRoleConsumption nameEq keyEq selected action tag checked edge role installed)
      (trans (cong (o20AttachedHeadRoleWord (Fired {before = first} {afterState = middle} nameEq keyEq action tag checked) edge ++) (o20AttachedRoleWordInvariant nameEq keyEq selected rest later roleLater installedLater))
        (appendAssociative (o20AttachedHeadRoleWord (Fired {before = first} {afterState = middle} nameEq keyEq action tag checked) edge) (o20AttachedRoleWord later)
          (o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry finalState)))))

0 o20ObservedRoleWordInvariant :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {first, finalState : SystemState name key value world error} -> {trace : Transitions first finalState} ->
  (observed : O19AttachedBody name key world error value nameEq selected trace) ->
  O20CanonicalTraceRoles trace -> InstalledTrace name key world error value nameEq keyEq selected trace ->
  (o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry first)) =
   o20ObservedRoleWord observed ++
     o20FiberRoleRemainder (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry finalState)))
o20ObservedRoleWordInvariant nameEq keyEq selected (ObservedCoreBody core scan) roles installed =
  o20AttachedRoleWordInvariant nameEq keyEq selected core scan roles installed
o20ObservedRoleWordInvariant nameEq keyEq selected (ObservedBundledBody core bundle scan) roles installed =
  o20AttachedRoleWordInvariant nameEq keyEq selected (appendTransitions core bundle) scan roles installed

||| Native activation word followed by the actual endpoint remainder equals
||| the source remainder. Every orchestration edge has its own role frame.
export
0 o20ActorRoleWordInvariant :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) ->
  (actors : ActorLifecycleOnly nameEq selected trace) ->
  O20CanonicalTraceRoles trace ->
  InstalledTrace name key world error value nameEq keyEq selected trace ->
  (o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry first)) =
   o20ActorLifecycleRoleWord actors ++ o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry finalState)))
o20ActorRoleWordInvariant nameEq keyEq selected trace only roles installed =
  o20ObservedRoleWordInvariant nameEq keyEq selected (o19ObserveAttachedBody nameEq selected trace only) roles installed

||| Split complete role certificates at a supplied ACTUAL trace cut. Both
||| segment certificates are produced by structural head/tail induction.
export
0 o20RolesAppendSplit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, finalState : SystemState name key value world error} ->
  (earlier : Transitions first middle) -> (later : Transitions middle finalState) ->
  O20CanonicalTraceRoles (appendTransitions earlier later) ->
  (O20CanonicalTraceRoles earlier, O20CanonicalTraceRoles later)
o20RolesAppendSplit NoTransitions later roles = (O20RolesEnd, roles)
o20RolesAppendSplit (MoreTransitions step rest) later (O20RolesStep role roles) =
  (O20RolesStep role (fst (o20RolesAppendSplit rest later roles)),
   snd (o20RolesAppendSplit rest later roles))

||| Every actual located canonical block satisfies the whole native role
||| invariant. Body roles are extracted from the supplied whole-word roles at
||| this block's OWN decomposition, not taken as another caller premise.
||| Its endpoint remainder is retained explicitly, not silently set to zero.
export
0 o20LocatedBlockRoleWordInvariant :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {selected : name} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected trace) ->
  O20CanonicalTraceRoles trace ->
  (o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry (blockStart block))) =
   o20ActorLifecycleRoleWord (blockActorOnly block) ++ o20FiberRoleRemainder
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry (blockEnd block))))
o20LocatedBlockRoleWordInvariant {nameEq} {keyEq} {selected} block roles =
  o20ActorRoleWordInvariant nameEq keyEq selected (blockBody block) (blockActorOnly block)
    (fst (o20RolesAppendSplit (blockBody block) (traceAfterBlock block)
      (snd (o20RolesAppendSplit (prefixToBlockOpening block)
        (appendTransitions (blockBody block) (traceAfterBlock block))
        (replace {p = O20CanonicalTraceRoles}
          (sym (trans
            (appendTransitionsAssociative (traceBeforeBlock block)
              (MoreTransitions (beginTransition (blockOpening block)) NoTransitions)
              (appendTransitions (blockBody block) (traceAfterBlock block)))
            (blockDecomposition block))) roles)))))
    (blockBodyInstalled block)
