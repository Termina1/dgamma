module DGamma.CP5ExactProjectedAdvance

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GuardLegalIndependent
import DGamma.CP5GuardLegalPhysical
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Lands
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native realization of a total paper stage includes a successful
||| callback for every typed capability and local input. This quantifies
||| over the pure local callback, not over a native action or its guards.
public export
TotalNativeStep : {key, world, error : Type} -> {value : key -> Type} ->
  {deps : List key} -> {provision : CoeffectSpec key} -> StepEffect key value world error deps provision -> Type
TotalNativeStep {key} {world} {value} {deps} {provision} step =
  (capability : DepValues key value deps) -> (input : LocalState key value world provision) ->
  (output : LocalState key value world provision **
    undo : (LocalState key value world provision -> LocalState key value world provision) **
      runStepEffect step capability input = Right (output, undo))

public export
retainedTag : {stage : Type} -> List stage -> RuleTag
retainedTag [] = LFinishTag
retainedTag (_ :: _) = LIterTag

public export
retainedCursor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {deps : List key} -> {provision : CoeffectSpec key} -> List (StepEffect key value world error deps provision) ->
  (LocalState key value world provision -> LocalState key value world provision) -> View name deps ->
  Lifecycle key value world error name deps provision
retainedCursor [] undo view = Active undo view
retainedCursor (next :: rest) undo view = Reloading (next :: rest) undo view

export
0 reachedExactRaw : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (source, target : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) -> registryWellFormed @{ne} @{ke} source = True ->
  applyAction @{ne} @{ke} action source = Just (tag, target) -> checkedApplyAction @{ne} @{ke} action source = Just (tag, target)
reachedExactRaw ne ke source target action tag valid fires = rewrite fires in
  rewrite preservationTheoremProof ne ke action source target tag valid fires in Refl

||| Check a literal nonempty cursor at a real projected cut. Its next
||| world and inverse are read from the callback at this cut, not borrowed
||| from the corresponding original. The control successor is the same.
export
0 reachedTotalAdvance : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (source : SystemState name key value world error) ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  {prior : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  lookupFiber @{ne} actor (registry source) = Just (MkFiber component parent bit table (Reloading (step :: rest) prior view)) ->
  registryWellFormed @{ne} @{ke} source = True ->
  targetMatches @{ne} (targetFiber @{ne} @{ke} (MkFiber component parent bit table (Reloading (step :: rest) prior view)) (registry source)) view = True ->
  (cap : DepValues key value (dependencies (componentDependencies component))) ->
  resolveCommittedValues @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies component)) view (registry source) = Just cap ->
  TotalNativeStep step ->
  (next : SystemState name key value world error **
   output : LocalState key value world (componentProvisions component) **
   undo : (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) **
   (checkedApplyAction @{ne} @{ke} (LAdvance actor) source = Just (retainedTag rest, next),
    lookupFiber @{ne} actor (registry next) = Just (MkFiber component parent bit (localTable output)
      (retainedCursor rest (pushLocalUndo @{ke} (componentProvisions component) prior undo) view))))
reachedTotalAdvance {name} {key} {world} {error} {value} ne ke actor source {component} {parent} {bit} {table} {view} {step} rest {prior}
    found valid matched cap resolved infallible =
  case infallible cap (MkLocalState (worldState source) (restrictOwnedPreservingOrder @{ke} (componentProvisions component) (ownedValues table))) of
    (output ** undo ** ran) => rebuild rest found matched output undo ran
  where
    0 rebuild : (remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
      lookupFiber @{ne} actor (registry source) = Just (MkFiber component parent bit table (Reloading (step :: remaining) prior view)) ->
      targetMatches @{ne} (targetFiber @{ne} @{ke} (MkFiber component parent bit table (Reloading (step :: remaining) prior view)) (registry source)) view = True ->
      (output : LocalState key value world (componentProvisions component)) ->
      (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
      runStepEffect step cap (MkLocalState (worldState source) (restrictOwnedPreservingOrder @{ke} (componentProvisions component) (ownedValues table))) = Right (output, undo) ->
      (next : SystemState name key value world error **
       outputR : LocalState key value world (componentProvisions component) **
       nativeUndo : (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) **
       (checkedApplyAction @{ne} @{ke} (LAdvance actor) source = Just (retainedTag remaining, next),
        lookupFiber @{ne} actor (registry next) = Just (MkFiber component parent bit (localTable outputR)
          (retainedCursor remaining (pushLocalUndo @{ke} (componentProvisions component) prior nativeUndo) view))))
    rebuild [] sourceFound stay output undo ran = (_ ** output ** undo **
      (reachedExactRaw ne ke source _ (LAdvance actor) LFinishTag valid (rewrite sourceFound in rewrite resolved in rewrite ran in rewrite stay in Refl),
       lookupReplacedFiber @{ne} actor (MkFiber component parent bit table (Reloading [step] prior view))
         (MkFiber component parent bit (localTable output) (Active (pushLocalUndo @{ke} (componentProvisions component) prior undo) view)) (registry source) sourceFound))
    rebuild (next :: later) sourceFound stay output undo ran = (_ ** output ** undo **
      (reachedExactRaw ne ke source _ (LAdvance actor) LIterTag valid (rewrite sourceFound in rewrite resolved in rewrite ran in rewrite stay in Refl),
       lookupReplacedFiber @{ne} actor (MkFiber component parent bit table (Reloading (step :: next :: later) prior view))
         (MkFiber component parent bit (localTable output) (Reloading (next :: later) (pushLocalUndo @{ke} (componentProvisions component) prior undo) view)) (registry source) sourceFound))

0 matchedPhysicalTag : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R61Forward whole) -> l3r61Lands label = False ->
  transitionTag (locatedTransition (forwardOccurrence label)) = retainedTag (forwardRest label)
matchedPhysicalTag (MkL3R61Forward _ _ _ _ _ _ _ _ _ (L3R61Landing _ _ _ _ _ _ _ _ _ _ _) _) Refl impossible
matchedPhysicalTag (MkL3R61Forward _ _ _ _ _ _ rest _ _ (L3R61Matched _ _ _ _ _ _ _ _ _ native) _) _ =
  case nativeDestination native of
    Left (empty, tag, _) => trans (cong transitionTag (nativeEdgeExact native)) (trans tag (sym (cong retainedTag empty)))
    Right (_ ** _ ** (nonempty, tag, _)) => trans (cong transitionTag (nativeEdgeExact native)) (trans tag (sym (cong retainedTag nonempty)))

export
0 moveAtCheckedCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last, before, afterState, cut, next : SystemState name key value world error} ->
  {whole : Transitions first last} -> {action : Action name key value world error} -> {tag : RuleTag} ->
  GuardLegalMove ne ke whole action tag before afterState ->
  checkedApplyAction @{ne} @{ke} action cut = Just (tag, next) -> GuardLegalMove ne ke whole action tag cut next
moveAtCheckedCut (CheckedGuardMove occurs _) check = CheckedGuardMove occurs check

||| Rebuild a retained, physically captured head at a guard-legal cut of
||| its own source. Its exact source ordinal survives in the move witness;
||| its target view and capability at the projected cut are actually read.
export
0 reachedRetainedPhysicalAdvance : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last, cut : SystemState name key value world error} ->
  {whole : Transitions first last} -> AlignedTransitions name key world error value ne ke whole ->
  (label : L3R61Forward whole) -> l3r61Lands label = False -> GuardLegalCut ne ke whole cut ->
  {parent : Parent name} -> {bit : Bool} -> {table : OwnedTable key value (componentProvisions (forwardComponent label))} ->
  {prior : LocalState key value world (componentProvisions (forwardComponent label)) ->
    LocalState key value world (componentProvisions (forwardComponent label))} ->
  lookupFiber @{ne} (forwardActor label) (registry cut) = Just
    (MkFiber (forwardComponent label) parent bit table (Reloading (forwardStep label :: forwardRest label) prior (forwardView label))) ->
  registryWellFormed @{ne} @{ke} cut = True ->
  targetMatches @{ne} (targetFiber @{ne} @{ke}
    (MkFiber (forwardComponent label) parent bit table (Reloading (forwardStep label :: forwardRest label) prior (forwardView label)))
    (registry cut)) (forwardView label) = True ->
  (cap : DepValues key value (dependencies (componentDependencies (forwardComponent label)))) ->
  resolveCommittedValues @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies (forwardComponent label)))
    (forwardView label) (registry cut) = Just cap -> TotalNativeStep (forwardStep label) ->
  (next : SystemState name key value world error **
   output : LocalState key value world (componentProvisions (forwardComponent label)) **
   undo : (LocalState key value world (componentProvisions (forwardComponent label)) -> LocalState key value world (componentProvisions (forwardComponent label))) **
   (GuardLegalMove ne ke whole (LAdvance (forwardActor label)) (transitionTag (locatedTransition (forwardOccurrence label))) cut next,
    GuardLegalCut ne ke whole next,
    lookupFiber @{ne} (forwardActor label) (registry next) = Just (MkFiber (forwardComponent label) parent bit (localTable output)
      (retainedCursor (forwardRest label) (pushLocalUndo @{ke} (componentProvisions (forwardComponent label)) prior undo) (forwardView label)))))
reachedRetainedPhysicalAdvance {ne} {ke} {cut} {whole} aligned label nonlanding reached found wf matched cap resolved progresses =
  case reachedTotalAdvance ne ke (forwardActor label) cut (forwardRest label) found wf matched cap resolved progresses of
    (next ** output ** undo ** (checked, cursor)) =>
      let 0 moved = moveAtCheckedCut (snd (locatedPhysicalMove aligned (forwardOccurrence label)))
            (trans checked (cong (\tag => Just (tag, next)) (sym (matchedPhysicalTag label nonlanding)))) in
        (next ** output ** undo ** (moved, GuardReached reached moved, cursor))
