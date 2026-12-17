module DGamma.CP5ExactProjectedRules

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP4DeletionSelectedOwn
import DGamma.CP4ParentSafety
import DGamma.CP5ExactFinalMask
import DGamma.CP5ExactProjectedAdvance
import DGamma.CP5ExactProjectedChecks
import DGamma.CP5ExactProjectedGuards
import DGamma.CP5ExactProjectedProviders
import DGamma.CP5ExactProjectedRows
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R51RetireProjection
import DGamma.CP5L3R56BeginProjection
import DGamma.CP5L3R56InactiveOwnProjection
import DGamma.CP5L3R58EmptyFinishProjection
import DGamma.CP5O20BeginObservationSpike
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
record ExactPickedRule {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (withdrawn : List name)
  {afterState, final : SystemState name key value world error} (tail : Transitions afterState final)
  (projected : SystemState name key value world error) (action : Action name key value world error) (tag : RuleTag) where
  constructor MkExactPickedRule
  pickedCut : SystemState name key value world error
  0 pickedChecked : checkedApplyAction @{ne} @{ke} action projected = Just (tag, pickedCut)
  0 pickedShape : ExactCutProjection ne withdrawn tail pickedCut

0 makePickedRule : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} ->
  {before, afterState, final, projected : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 actual : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
  (tail : Transitions afterState final) ->
  ExactCutProjection ne withdrawn (MoreTransitions (Fired {before} {afterState} ne ke action tag actual) tail) projected ->
  (next : SystemState name key value world error) -> (0 check : checkedApplyAction @{ne} @{ke} action projected = Just (tag, next)) ->
  ExactProjectedRow {name} {key} {world} {error} {value} withdrawn (actionOwner action) (exactFinalMask ne tail (actionOwner action))
    (lookupFiber {name} {key} {value} {world} {error} @{ne} (actionOwner action) (registry afterState))
    (lookupFiber {name} {key} {value} {world} {error} @{ne} (actionOwner action) (registry next)) ->
  ExactPickedRule ne ke withdrawn tail projected action tag
makePickedRule ne ke {projected} action tag actual tail beforeFrame next check own =
  MkExactPickedRule next check (exactAdvanceCutProjection ne ke action tag actual tail beforeFrame
    (\actor, apart => l3r48CheckedForeignLookup ne ke actor projected next action tag check apart) own)

||| Rebuild a kept Begin and the native shape of its exact continuation.
||| The established source-provider mask exposes the whole projected view.
export
0 exactRebuildBegin : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} -> (actor : name) ->
  {before, opened, final, projected : SystemState name key value world error} ->
  (opening : BeginStep ne ke actor before opened) -> (tail : Transitions opened final) ->
  AlignedTransitions name key world error value ne ke tail -> exactFinalMask ne tail actor = True ->
  quiet @{ne} @{ke} final = True -> ExactProjectedProviders ne ke withdrawn (MoreTransitions (beginTransition opening) tail) projected ->
  ExactPickedRule ne ke withdrawn tail projected (LBegin actor) LBeginTag
exactRebuildBegin {name} {key} {world} {error} {value} ne ke {withdrawn} actor {before} {opened} {final} {projected}
    opening tail aligned kept quietEnd frame = build (o20ObserveActualBegin ne ke actor before opened opening)
  where
    0 outside : Not (Elem actor withdrawn)
    outside = finalActiveRetained frame actor (snd (exactMaskCertificate ne ke actor aligned kept))

    0 build : O20BeginObservation name key world error value ne ke actor before opened -> ExactPickedRule ne ke withdrawn tail projected (LBegin actor) LBeginTag
    build (MkO20BeginObservation component parent table view found resolved afterShape) =
      case checkProjectedBegin ne ke actor projected component parent view idleFound projectedTarget (providerCutValid frame) of
        (next ** (checked, nextFound)) => makePickedRule ne ke (LBegin actor) LBeginTag (beginEquation opening) tail
          (providerShape frame) next checked
          (replace {p = \bit => ExactProjectedRow {name} {key} {world} {error} {value} withdrawn actor bit
            (lookupFiber @{ne} actor (registry opened)) (lookupFiber @{ne} actor (registry next))}
            (sym kept) (exactProjectionByLookups (sym atOpen) (sym nextFound) (ExactLiveRow outside ExactProjectedReloading)))
      where
        0 originalCell : Fiber name key value world error
        originalCell = MkFiber component parent False table (Inactive Nothing)

        0 openedCell : Fiber name key value world error
        openedCell = MkFiber component parent False table (Reloading (componentProgram component) id view)

        0 atOpen : lookupFiber @{ne} actor (registry opened) = Just openedCell
        atOpen = trans (cong (\state : SystemState name key value world error => lookupFiber @{ne} actor (registry state)) (sym afterShape))
          (lookupReplacedFiber @{ne} actor originalCell openedCell (registry before) found)

        0 idleFound : lookupFiber @{ne} actor (registry projected) = Just (MkFiber component parent False emptyOwned (Inactive Nothing))
        idleFound = exactIdleLookup originalCell
          (replace {p = \bit => ExactProjectedRow {name} {key} {world} {error} {value} withdrawn actor bit (Just originalCell)
            (lookupFiber @{ne} actor (registry projected))}
            (exactMaskUninstalled ne actor (MoreTransitions (beginTransition opening) tail) (installedAtFound ne actor before originalCell found))
            (exactProjectionByLookups found Refl (providerShape frame actor))) outside

        0 projectedTarget : resolveView @{ne} @{ke} {value} {world} {error}
          (dependencies (componentDependencies component)) (registry projected) = Just view
        projectedTarget = exactProjectedOpening ne ke actor {projected} opening tail aligned kept quietEnd frame (viewProviders view)
          (MkCommittedSnapshot openedCell atOpen view Refl Refl) Refl

0 sameTargetView : {name, key : Type} -> {deps : List key} ->
  (ne : DecEq name) -> (view : View name deps) -> targetMatches @{ne} (Just view) view = True
sameTargetView ne EmptyView = Refl
sameTargetView ne (ProviderView n rest) with (decEq @{ne} n n)
  sameTargetView ne (ProviderView n rest) | Yes Refl = sameTargetView ne rest
  sameTargetView ne (ProviderView n rest) | No apart = void (apart Refl)

0 projectedTargetMatches : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (s : SystemState name key value world error) ->
  (fiber : Fiber name key value world error) -> (view : View name (dependencies (componentDependencies (fiberComponent fiber)))) ->
  retired fiber = False -> resolveView @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies (fiberComponent fiber)))
    (registry s) = Just view -> targetMatches @{ne} (targetFiber @{ne} @{ke} fiber (registry s)) view = True
projectedTargetMatches ne ke s (MkFiber _ _ False _ _) view Refl resolved = rewrite resolved in sameTargetView ne view

0 sameAdvanceShape : {name, key, world, error : Type} -> {value : key -> Type} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {left, right : OwnedTable key value (componentProvisions component)} ->
  {ul, ur : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  ExactProjectedCursor (MkFiber component parent bit left (retainedCursor rest ul view))
    (MkFiber component parent bit right (retainedCursor rest ur view))
sameAdvanceShape [] = ExactProjectedActive
sameAdvanceShape (_ :: _) = ExactProjectedReloading

0 unfoldNativeDestination : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {before, afterState : SystemState name key value world error} ->
  {edge : Transition before afterState} -> {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {accum : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (native : L3R48NativeYield ne ke actor edge component view step rest accum) ->
  (nativeTag native = retainedTag rest,
   lookupFiber @{ne} actor (registry afterState) = Just (MkFiber component (nativeParent native) (nativeBit native)
     (localTable (stageAfter (nativeEvaluation native)))
     (retainedCursor rest (pushLocalUndo @{ke} (componentProvisions component) accum (stageInverse (nativeEvaluation native))) view)))
unfoldNativeDestination native = case nativeDestination native of
  Left (nil, tag, row) => rewrite nil in (tag, row)
  Right (_ ** _ ** (nonempty, tag, row)) => case nonempty of Refl => (tag, row)

0 nativeMatchedNotRetired : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {before, afterState : SystemState name key value world error} ->
  {edge : Transition before afterState} -> {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {accum : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (native : L3R48NativeYield ne ke actor edge component view step rest accum) -> nativeBit native = False
nativeMatchedNotRetired {name} {key} {world} {error} {value} {ne} {ke} {actor} {before} {afterState}
    {component} {view} {step} {rest} {accum} native = inspectBit (nativeBit native) Refl
  where
    0 rejectTag : (program : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
      Not (retainedTag program = LDivertTag)
    rejectTag [] Refl impossible
    rejectTag (_ :: _) Refl impossible

    0 inspectBit : (bit : Bool) -> nativeBit native = bit -> nativeBit native = False
    inspectBit False yes = yes
    inspectBit True wasRetired = void (rejectTag rest (trans (sym (fst (unfoldNativeDestination native)))
      (cong fst (justInjective (trans (sym raw) impossibleLanding)))))
      where
        0 raw : applyAction @{ne} @{ke} (LAdvance actor) before = Just (nativeTag native, afterState)
        raw = checkedActionProjects ne ke (LAdvance actor) before afterState (nativeTag native) (nativeChecked native)

        0 impossibleLanding : applyAction @{ne} @{ke} (LAdvance actor) before = Just (LDivertTag,
          MkSystemState (localWorld (stageAfter (nativeEvaluation native))) (replaceBinding @{ne} actor
            (MkFiber component (nativeParent native) (nativeBit native) (localTable (stageAfter (nativeEvaluation native)))
              (Unloading (pushLocalUndo @{ke} (componentProvisions component) accum (stageInverse (nativeEvaluation native))) view Nothing))
            (registry before)))
        impossibleLanding = rewrite nativeSource native in rewrite stageCapabilityRead (nativeEvaluation native) in
          rewrite stageRan (nativeEvaluation native) in rewrite wasRetired in Refl

||| Replay the live matched native head using its literal capability
||| lookup and total local implementation at the new ambient. Only the
||| projected runtime fields come from the projected callback yield.
export
0 exactRebuildNonemptyAdvance : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} -> (actor : name) ->
  {before, afterState, final, projected : SystemState name key value world error} -> {edge : Transition before afterState} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {accum : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (origin : L3R48NativeYield ne ke actor edge component view step rest accum) -> (tail : Transitions afterState final) ->
  AlignedTransitions name key world error value ne ke tail -> exactFinalMask ne tail actor = True ->
  registryWellFormed @{ne} @{ke} before = True -> quiet @{ne} @{ke} final = True ->
  ExactProjectedProviders ne ke withdrawn (MoreTransitions edge tail) projected -> TotalNativeStep step ->
  ExactPickedRule ne ke withdrawn tail projected (LAdvance actor) (nativeTag origin)
exactRebuildNonemptyAdvance {name} {key} {world} {error} {value} ne ke {withdrawn} actor {before} {afterState} {final} {projected}
    {edge} {component} {view} {step} {rest} {accum} origin tail aligned kept valid quietEnd frame runnable =
  case exactLiveLookup (MkFiber component (nativeParent origin) (nativeBit origin) (nativeTable origin) (Reloading (step :: rest) accum view))
      (replace {p = \bit => ExactProjectedRow {name} {key} {world} {error} {value} withdrawn actor bit
        (Just (MkFiber component (nativeParent origin) (nativeBit origin) (nativeTable origin) (Reloading (step :: rest) accum view)))
        (lookupFiber @{ne} actor (registry projected))} beforeKept
        (exactProjectionByLookups (nativeSource origin) Refl (providerShape frame actor))) outside of
    (projectedFiber ** (found, shape)) => runChecked projectedFiber found shape
  where
    0 outside : Not (Elem actor withdrawn)
    outside = finalActiveRetained frame actor (snd (exactMaskCertificate ne ke actor aligned kept))

    0 beforeKept : exactFinalMask ne (MoreTransitions edge tail) actor = True
    beforeKept = rewrite installedAtFound ne actor before
      (MkFiber component (nativeParent origin) (nativeBit origin) (nativeTable origin) (Reloading (step :: rest) accum view)) (nativeSource origin) in kept

    0 alignHere : AlignedTransitions name key world error value ne ke (MoreTransitions edge tail)
    alignHere = replace {p = \actual => AlignedTransitions name key world error value ne ke (MoreTransitions actual tail)}
      (sym (nativeEdgeExact origin)) (AlignedStep (LAdvance actor) (nativeTag origin) (nativeChecked origin) tail aligned)

    0 makeFrame : (next : SystemState name key value world error) ->
      (0 check : checkedApplyAction @{ne} @{ke} (LAdvance actor) projected = Just (nativeTag origin, next)) ->
      ExactProjectedRow {name} {key} {world} {error} {value} withdrawn actor (exactFinalMask ne tail actor)
        (lookupFiber @{ne} actor (registry afterState)) (lookupFiber @{ne} actor (registry next)) ->
      ExactPickedRule ne ke withdrawn tail projected (LAdvance actor) (nativeTag origin)
    makeFrame next check at = makePickedRule ne ke (LAdvance actor) (nativeTag origin) (nativeChecked origin) tail
      (replace {p = \actual => ExactCutProjection ne withdrawn (MoreTransitions actual tail) projected}
        (nativeEdgeExact origin) (providerShape frame)) next check at

    0 runChecked : (projectedFiber : Fiber name key value world error) -> lookupFiber @{ne} actor (registry projected) = Just projectedFiber ->
      ExactProjectedCursor (MkFiber component (nativeParent origin) (nativeBit origin) (nativeTable origin) (Reloading (step :: rest) accum view)) projectedFiber ->
      ExactPickedRule ne ke withdrawn tail projected (LAdvance actor) (nativeTag origin)
    runChecked _ found (ExactProjectedReloading {r = table} {ru = projectedUndo}) =
      case exactProjectedCommitted ne ke actor (MoreTransitions edge tail) alignHere beforeKept valid quietEnd frame (viewProviders view)
        (MkCommittedSnapshot (MkFiber component (nativeParent origin) (nativeBit origin) (nativeTable origin) (Reloading (step :: rest) accum view))
          (nativeSource origin) view Refl Refl) of
        (target, resolves) => case reachedTotalAdvance ne ke actor projected rest found (providerCutValid frame)
            (projectedTargetMatches ne ke projected
              (MkFiber component (nativeParent origin) (nativeBit origin) table (Reloading (step :: rest) projectedUndo view)) view
              (nativeMatchedNotRetired origin) target)
            (stageCapability (nativeEvaluation origin)) (trans resolves (stageCapabilityRead (nativeEvaluation origin))) runnable of
          (next ** output ** undo ** (checked, nextFound)) => case unfoldNativeDestination origin of
            (tagAgrees, sourceFound) => makeFrame next (trans checked (cong (\tag => Just (tag, next)) (sym tagAgrees)))
              (replace {p = \bit => ExactProjectedRow {name} {key} {world} {error} {value} withdrawn actor bit
                (lookupFiber @{ne} actor (registry afterState)) (lookupFiber @{ne} actor (registry next))}
                (sym kept) (exactProjectionByLookups (sym sourceFound) (sym nextFound) (ExactLiveRow outside (sameAdvanceShape rest))))

0 matchedBitIsFalse : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (s : SystemState name key value world error) ->
  (cell : Fiber name key value world error) -> (view : View name (dependencies (componentDependencies (fiberComponent cell)))) ->
  targetMatches @{ne} (targetFiber @{ne} @{ke} cell (registry s)) view = True -> retired cell = False
matchedBitIsFalse ne ke s (MkFiber _ _ False _ _) view _ = Refl
matchedBitIsFalse ne ke s (MkFiber _ _ True _ _) view Refl impossible

||| Empty Finish rechecks the actual committed view too, but invokes no
||| callback and leaves the projected effect state unchanged.
export
0 exactRebuildEmptyFinish : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} -> (actor : name) ->
  {before, afterState, final, projected : SystemState name key value world error} ->
  (tag : RuleTag) -> (0 actual : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, afterState)) ->
  (tail : Transitions afterState final) -> AlignedTransitions name key world error value ne ke tail ->
  exactFinalMask ne tail actor = True -> registryWellFormed @{ne} @{ke} before = True -> quiet @{ne} @{ke} final = True ->
  ExactProjectedProviders ne ke withdrawn (MoreTransitions (Fired {before} {afterState} ne ke (LAdvance actor) tag actual) tail) projected ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} -> {view : View name (dependencies (componentDependencies component))} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  lookupFiber @{ne} actor (registry before) = Just (MkFiber component parent bit table (Reloading [] undo view)) ->
  (projectedStep : ExactPickedRule ne ke withdrawn tail projected (LAdvance actor) tag **
    (tag = LFinishTag, EffectStateRelated ke (projectEffectState @{ne} projected) (projectEffectState @{ne} (pickedCut projectedStep))))
exactRebuildEmptyFinish {name} {key} {world} {error} {value} ne ke {withdrawn} actor {before} {afterState} {final} {projected}
    tag actual tail aligned kept valid quietEnd frame {component} {parent} {bit} {table} {view} {undo} found =
  inspect (targetMatches @{ne} (targetFiber @{ne} @{ke} (MkFiber component parent bit table (Reloading [] undo view)) (registry before)) view) Refl
  where
    0 result : Type
    result = (projectedStep : ExactPickedRule ne ke withdrawn tail projected (LAdvance actor) tag **
      (tag = LFinishTag, EffectStateRelated ke (projectEffectState @{ne} projected) (projectEffectState @{ne} (pickedCut projectedStep))))

    0 raw : applyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, afterState)
    raw = checkedActionProjects ne ke (LAdvance actor) before afterState tag actual

    0 beforeKept : exactFinalMask ne (MoreTransitions (Fired {before} {afterState} ne ke (LAdvance actor) tag actual) tail) actor = True
    beforeKept = rewrite installedAtFound ne actor before (MkFiber component parent bit table (Reloading [] undo view)) found in kept

    0 outside : Not (Elem actor withdrawn)
    outside = finalActiveRetained frame actor (snd (exactMaskCertificate ne ke actor aligned kept))

    0 rebuild : targetMatches @{ne} (targetFiber @{ne} @{ke} (MkFiber component parent bit table (Reloading [] undo view)) (registry before)) view = True ->
      (projectedFiber : Fiber name key value world error) -> lookupFiber @{ne} actor (registry projected) = Just projectedFiber ->
      ExactProjectedCursor (MkFiber component parent bit table (Reloading [] undo view)) projectedFiber -> result
    rebuild matched _ projectedFound (ExactProjectedReloading {r = projectedTable} {ru = projectedUndo}) =
      case exactProjectedCommitted ne ke actor (MoreTransitions (Fired {before} {afterState} ne ke (LAdvance actor) tag actual) tail)
          (AlignedStep (LAdvance actor) tag actual tail aligned) beforeKept valid quietEnd frame (viewProviders view)
          (MkCommittedSnapshot (MkFiber component parent bit table (Reloading [] undo view)) found view Refl Refl) of
        (target, _) => case checkProjectedEmptyFinish ne ke actor projected projectedFound
            (projectedTargetMatches ne ke projected (MkFiber component parent bit projectedTable (Reloading [] projectedUndo view)) view
              (matchedBitIsFalse ne ke before (MkFiber component parent bit table (Reloading [] undo view)) view matched) target) (providerCutValid frame) of
          (next ** (checked, nextFound)) => case justInjective (trans (sym raw) (finishRaw matched)) of
            Refl => (makePickedRule ne ke (LAdvance actor) LFinishTag actual tail (providerShape frame) next checked
                (replace {p = \masked => ExactProjectedRow {name} {key} {world} {error} {value} withdrawn actor masked
                   (lookupFiber @{ne} actor (registry afterState)) (lookupFiber @{ne} actor (registry next))}
                  (sym kept) (exactProjectionByLookups
                    (sym (lookupReplacedFiber @{ne} actor (MkFiber component parent bit table (Reloading [] undo view))
                      (MkFiber component parent bit table (Active undo view)) (registry before) found)) (sym nextFound)
                    (ExactLiveRow outside ExactProjectedActive))) **
                (Refl, l3r58EmptyFinishProjection ne ke actor checked projectedFound))
      where
        0 finishRaw : targetMatches @{ne} (targetFiber @{ne} @{ke} (MkFiber component parent bit table (Reloading [] undo view)) (registry before)) view = True ->
          applyAction @{ne} @{ke} (LAdvance actor) before = Just (LFinishTag, MkSystemState (worldState before)
            (replaceBinding @{ne} actor (MkFiber component parent bit table (Active undo view)) (registry before)))
        finishRaw matched = rewrite found in rewrite matched in Refl

    0 inspect : (matches : Bool) -> targetMatches @{ne} (targetFiber @{ne} @{ke} (MkFiber component parent bit table (Reloading [] undo view)) (registry before)) view = matches -> result
    inspect True matched =
      case exactLiveLookup (MkFiber component parent bit table (Reloading [] undo view))
        (replace {p = \mask => ExactProjectedRow {name} {key} {world} {error} {value} withdrawn actor mask
          (Just (MkFiber component parent bit table (Reloading [] undo view))) (lookupFiber @{ne} actor (registry projected))}
          beforeKept (exactProjectionByLookups found Refl (providerShape frame actor))) outside of
        (projectedFiber ** (projectedFound, shape)) => rebuild matched projectedFiber projectedFound shape
    inspect False missed = case justInjective (trans (sym raw) diverts) of
      Refl => void (exactMaskNoUnloading actor aligned kept
        (rewrite lookupReplacedFiber @{ne} actor (MkFiber component parent bit table (Reloading [] undo view))
          (MkFiber component parent bit table (Unloading undo view Nothing)) (registry before) found in Refl))
      where
        0 diverts : applyAction @{ne} @{ke} (LAdvance actor) before = Just (LDivertTag, MkSystemState (worldState before)
          (replaceBinding @{ne} actor (MkFiber component parent bit table (Unloading undo view Nothing)) (registry before)))
        diverts = rewrite found in rewrite missed in Refl

||| Reauthenticate a retained child license at the actual projected parent
||| cursor. Literal stage, continuation, rank, and catalogue remain fixed;
||| the accumulator in the new proof is obtained from the projected row.
export
0 exactProjectedRegistration : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} -> {withdrawn : List name} ->
  {before, final, projected : SystemState name key value world error} -> {suffix : Transitions before final} ->
  {parent : name} -> {child : Component key value world error} ->
  ExactCutProjection ne withdrawn suffix projected -> exactFinalMask ne suffix parent = True -> Not (Elem parent withdrawn) ->
  (old : ParentRegistrationYield protocol ne parent child before) ->
  (licensed : ParentRegistrationYield protocol ne parent child projected ** yieldTag licensed = yieldTag old)
exactProjectedRegistration {name} {key} {world} {error} {value} {protocol} {ne} {withdrawn} {projected} {suffix} {parent} {child}
    frame kept outside old = case exactLiveLookup (parentFiberAtYield old)
      (replace {p = \bit => ExactProjectedRow {name} {key} {world} {error} {value} withdrawn parent bit (Just (parentFiberAtYield old))
        (lookupFiber @{ne} parent (registry projected))} kept
        (exactProjectionByLookups (parentFoundAtYield old) Refl (frame parent))) outside of
    (new ** (found, cursor)) => move old new found cursor
  where
    0 move : (old : ParentRegistrationYield protocol ne parent child before) -> (new : Fiber name key value world error) ->
      lookupFiber @{ne} parent (registry projected) = Just new -> ExactProjectedCursor (parentFiberAtYield old) new ->
      (seen : ParentRegistrationYield protocol ne parent child projected ** yieldTag seen = yieldTag old)
    move (MkParentRegistrationYield _ _ stage tail _ view Refl belongs a b ranked childRanked tag yields entry)
        _ found (ExactProjectedReloading {comp} {parent = parentPtr} {retired} {r} {ru}) =
      (MkParentRegistrationYield (MkFiber comp parentPtr retired r (Reloading (stage :: tail) ru view))
        found stage tail ru view Refl belongs a b ranked childRanked tag yields entry ** Refl)

0 sameInstalledRetirement : {name, key, world, error : Type} -> {value : key -> Type} ->
  (cell : Fiber name key value world error) -> installed (fiberLifecycle cell) = installed (fiberLifecycle (retireFiber cell))
sameInstalledRetirement (MkFiber _ _ _ _ _) = Refl

export
0 exactRebuildRetire : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} -> (actor : name) ->
  {before, afterState, final, projected : SystemState name key value world error} ->
  (tag : RuleTag) -> (0 actual : checkedApplyAction @{ne} @{ke} (ORetire actor) before = Just (tag, afterState)) ->
  (tail : Transitions afterState final) ->
  ExactCutProjection ne withdrawn (MoreTransitions (Fired {before} {afterState} ne ke (ORetire actor) tag actual) tail) projected ->
  Not (Elem actor withdrawn) -> registryWellFormed @{ne} @{ke} projected = True ->
  (step : ExactPickedRule ne ke withdrawn tail projected (ORetire actor) tag ** tag = ORetireTag)
exactRebuildRetire {name} {key} {world} {error} {value} ne ke {withdrawn} actor {before = MkSystemState ambient rows} {afterState} {final} {projected}
    tag actual tail frame outside valid =
  rebuild tag afterState actual tail frame (retireSuccessView ne ke actor ambient rows tag afterState
    (checkedActionProjects ne ke (ORetire actor) (MkSystemState ambient rows) afterState tag actual))
  where
    0 rebuild : (rule : RuleTag) -> (after : SystemState name key value world error) ->
      (0 fired : checkedApplyAction @{ne} @{ke} (ORetire actor) (MkSystemState ambient rows) = Just (rule, after)) ->
      (rest : Transitions after final) -> ExactCutProjection ne withdrawn (MoreTransitions (Fired {before = MkSystemState ambient rows} {afterState = after} ne ke (ORetire actor) rule fired) rest) projected ->
      RetireSuccessView name key world error value ne actor ambient rows rule after ->
      (step : ExactPickedRule ne ke withdrawn rest projected (ORetire actor) rule ** rule = ORetireTag)
    rebuild _ _ fired rest projectedFrame (MkRetireSuccessView old found) =
      case exactProjectedPresent old (exactProjectionByLookups found Refl (projectedFrame actor)) outside of
        (chosen ** (atProjected)) => case checkProjectedRetire ne ke actor projected chosen atProjected valid of
          (next ** (checked, nextOwner)) =>
            (makePickedRule ne ke (ORetire actor) ORetireTag fired rest projectedFrame next checked
              (exactProjectionByLookups (sym oldOwner) (sym nextOwner) (exactRowRetire old chosen
                (replace {p = \keep => ExactProjectedRow {name} {key} {world} {error} {value} withdrawn actor keep (Just old) (Just chosen)}
                  (exactMaskForeignSuffix ne (Fired {before = MkSystemState ambient rows} ne ke (ORetire actor) ORetireTag fired) rest actor stillInstalled)
                  (exactProjectionByLookups found atProjected (projectedFrame actor))))) ** Refl)
      where
        0 oldOwner : lookupFiber @{ne} actor (replaceBinding @{ne} actor (retireFiber old) rows) = Just (retireFiber old)
        oldOwner = lookupReplacedFiber @{ne} actor old (retireFiber old) rows found

        0 stillInstalled : installedAt @{ne} actor (the (SystemState name key value world error) (MkSystemState ambient rows)) =
          installedAt @{ne} actor (the (SystemState name key value world error) (MkSystemState ambient (replaceBinding @{ne} actor (retireFiber old) rows)))
        stillInstalled = trans (installedAtFound ne actor (MkSystemState ambient rows) old found)
          (trans (sameInstalledRetirement old) (sym (installedAtFound ne actor
            (MkSystemState ambient (replaceBinding @{ne} actor (retireFiber old) rows)) (retireFiber old) oldOwner)))

0 missingProjectRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (s : SystemState name key value world error) ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry s) = Nothing ->
  bindings (effectTables (projectEffectState @{ne} s) actor) = []
missingProjectRow ne actor (MkSystemState _ _) absent = rewrite absent in Refl

0 idleProjectRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (s : SystemState name key value world error) ->
  (f : Fiber name key value world error) -> lookupFiber @{ne} actor (registry s) = Just (exactIdleCell f) ->
  bindings (effectTables (projectEffectState @{ne} s) actor) = []
idleProjectRow ne actor (MkSystemState _ _) (MkFiber _ _ _ _ _) known = rewrite known in Refl

0 idleNoInstalled : {name, key, world, error : Type} -> {value : key -> Type} ->
  (cell : Fiber name key value world error) -> installed (fiberLifecycle (exactIdleCell cell)) = False
idleNoInstalled (MkFiber _ _ _ _ _) = Refl

export
0 exactRebuildInsert : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} -> (actor : name) ->
  (parent : Parent name) -> (component : Component key value world error) ->
  {before, afterState, final, projected : SystemState name key value world error} ->
  (tag : RuleTag) -> (0 actual : checkedApplyAction @{ne} @{ke} (OInsert actor parent component) before = Just (tag, afterState)) ->
  (tail : Transitions afterState final) ->
  ExactCutProjection ne withdrawn (MoreTransitions (Fired {before} {afterState} ne ke (OInsert actor parent component) tag actual) tail) projected ->
  Not (Elem actor withdrawn) -> ExactParentSurvives withdrawn parent -> registryWellFormed @{ne} @{ke} projected = True ->
  (step : ExactPickedRule ne ke withdrawn tail projected (OInsert actor parent component) tag **
    (tag = OInsertTag, EffectStateRelated ke (projectEffectState @{ne} projected) (projectEffectState @{ne} (pickedCut step))))
exactRebuildInsert {name} {key} {world} {error} {value} ne ke {withdrawn} actor parent component
    {before = MkSystemState ambient rows} {afterState} {final} {projected} tag actual tail frame outside parentKept valid =
  rebuild tag afterState actual tail frame (foreignInsertPlanView ne ke actor parent component ambient rows tag afterState
    (checkedActionProjects ne ke (OInsert actor parent component) (MkSystemState ambient rows) afterState tag actual))
  where
    0 rebuild : (rule : RuleTag) -> (after : SystemState name key value world error) ->
      (0 fired : checkedApplyAction @{ne} @{ke} (OInsert actor parent component) (MkSystemState ambient rows) = Just (rule, after)) ->
      (rest : Transitions after final) -> ExactCutProjection ne withdrawn
        (MoreTransitions (Fired {before = MkSystemState ambient rows} {afterState = after} ne ke (OInsert actor parent component) rule fired) rest) projected ->
      ForeignInsertPlanView name key world error value ne ke actor parent component ambient rows rule after ->
      (step : ExactPickedRule ne ke withdrawn rest projected (OInsert actor parent component) rule **
        (rule = OInsertTag, EffectStateRelated ke (projectEffectState @{ne} projected) (projectEffectState @{ne} (pickedCut step))))
    rebuild _ _ fired rest projectedFrame (MkForeignInsertPlanView absent guards) =
      case checkProjectedInsert ne ke actor projected parent component freshHere
          (exactProjectedParentPresent {projected} {suffix = MoreTransitions (Fired {before = MkSystemState ambient rows} ne ke (OInsert actor parent component) OInsertTag fired) rest}
            projectedFrame parent parentKept (boolAndLeft _ _ guards))
          (exactProjectedDisjoint {projected} {suffix = MoreTransitions (Fired {before = MkSystemState ambient rows} ne ke (OInsert actor parent component) OInsertTag fired) rest}
            projectedFrame (componentProvisions component) (boolAndRight _ _ guards)) valid of
        (next ** (checked, nextOwner)) =>
          (makePickedRule ne ke (OInsert actor parent component) OInsertTag fired rest projectedFrame next checked
            (replace {p = \mask => ExactProjectedRow {name} {key} {world} {error} {value} withdrawn actor mask
              (lookupFiber @{ne} actor (registry (MkSystemState ambient (insertBinding @{ne} actor (freshFiber component parent) rows absent))))
              (lookupFiber @{ne} actor (registry next))}
              (sym (exactMaskUninstalled ne actor rest stopped))
              (exactProjectionByLookups (sym oldOwner) (sym nextOwner) (ExactIdleRow outside))) **
             (Refl, l3r56InactiveOwnProjection ne ke (OInsert actor parent component) OInsertTag checked
               (installedAtMissing ne actor projected Nothing freshHere Refl) (missingProjectRow ne actor projected freshHere)))
      where
        0 missing : {old : Maybe (Fiber name key value world error)} ->
          ExactProjectedRow withdrawn actor (exactFinalMask ne (MoreTransitions (Fired {before = MkSystemState ambient rows}
            ne ke (OInsert actor parent component) OInsertTag fired) rest) actor) Nothing old -> old = Nothing
        missing ExactBothMissing = Refl

        0 freshHere : lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry projected) = Nothing
        freshHere = missing (exactProjectionByLookups absent Refl (projectedFrame actor))

        0 oldOwner : lookupFiber @{ne} actor (insertBinding @{ne} actor (freshFiber component parent) rows absent) = Just (freshFiber component parent)
        oldOwner = lookupInserted @{ne} actor (freshFiber component parent) rows absent

        0 stopped : installedAt @{ne} actor (the (SystemState name key value world error)
          (MkSystemState ambient (insertBinding @{ne} actor (freshFiber component parent) rows absent))) = False
        stopped = installedAtFound ne actor (MkSystemState ambient (insertBinding @{ne} actor (freshFiber component parent) rows absent))
          (freshFiber component parent) oldOwner

export
0 exactRebuildRemove : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} -> (actor : name) ->
  {before, afterState, final, projected : SystemState name key value world error} ->
  (tag : RuleTag) -> (0 actual : checkedApplyAction @{ne} @{ke} (ORemove actor) before = Just (tag, afterState)) ->
  (tail : Transitions afterState final) ->
  ExactCutProjection ne withdrawn (MoreTransitions (Fired {before} {afterState} ne ke (ORemove actor) tag actual) tail) projected ->
  Not (Elem actor withdrawn) -> registryWellFormed @{ne} @{ke} projected = True ->
  (step : ExactPickedRule ne ke withdrawn tail projected (ORemove actor) tag **
    (tag = ORemoveTag, EffectStateRelated ke (projectEffectState @{ne} projected) (projectEffectState @{ne} (pickedCut step))))
exactRebuildRemove {name} {key} {world} {error} {value} ne ke {withdrawn} actor {before = MkSystemState ambient rows} {afterState} {final} {projected}
    tag actual tail frame outside valid =
  rebuild tag afterState actual tail frame (removeSuccessView ne ke actor ambient rows tag afterState
    (checkedActionProjects ne ke (ORemove actor) (MkSystemState ambient rows) afterState tag actual))
  where
    0 rebuild : (rule : RuleTag) -> (after : SystemState name key value world error) ->
      (0 fired : checkedApplyAction @{ne} @{ke} (ORemove actor) (MkSystemState ambient rows) = Just (rule, after)) ->
      (rest : Transitions after final) -> ExactCutProjection ne withdrawn
        (MoreTransitions (Fired {before = MkSystemState ambient rows} {afterState = after} ne ke (ORemove actor) rule fired) rest) projected ->
      RemoveSuccessView name key world error value ne actor ambient rows rule after ->
      (step : ExactPickedRule ne ke withdrawn rest projected (ORemove actor) rule **
        (rule = ORemoveTag, EffectStateRelated ke (projectEffectState @{ne} projected) (projectEffectState @{ne} (pickedCut step))))
    rebuild _ _ _ _ _ (MkRemoveSuccessView (MkFiber _ _ False _ _) found accepts _) = void (uninhabited accepts)
    rebuild _ _ _ _ _ (MkRemoveSuccessView (MkFiber _ _ True _ (Active _ _)) found accepts _) = void (uninhabited accepts)
    rebuild _ _ _ _ _ (MkRemoveSuccessView (MkFiber _ _ True _ (Reloading _ _ _)) found accepts _) = void (uninhabited accepts)
    rebuild _ _ _ _ _ (MkRemoveSuccessView (MkFiber _ _ True _ (Unloading _ _ _)) found accepts _) = void (uninhabited accepts)
    rebuild _ _ fired rest projectedFrame (MkRemoveSuccessView cell@(MkFiber component parent True _ (Inactive _)) found _ childless) =
      case checkProjectedRemove ne ke actor projected (exactIdleCell cell) idle Refl Refl
          (exactProjectedChildless {projected} {suffix = MoreTransitions (Fired {before = MkSystemState ambient rows} ne ke (ORemove actor) ORemoveTag fired) rest}
            projectedFrame actor childless) valid of
        (next ** (checked, nextOwner)) =>
          (makePickedRule ne ke (ORemove actor) ORemoveTag fired rest projectedFrame next checked
            (exactProjectionByLookups (sym (lookupDeleteSelf @{ne} actor rows)) (sym nextOwner) ExactBothMissing) **
             (Refl, l3r56InactiveOwnProjection ne ke (ORemove actor) ORemoveTag checked
                (trans (installedAtFound ne actor projected (exactIdleCell cell) idle) (idleNoInstalled cell)) (idleProjectRow ne actor projected cell idle)))
      where
        0 idle : lookupFiber @{ne} actor (registry projected) = Just (exactIdleCell cell)
        idle = exactIdleLookup cell
          (replace {p = \mask => ExactProjectedRow {name} {key} {world} {error} {value} withdrawn actor mask (Just cell)
              (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry projected))}
            (exactMaskUninstalled ne actor (MoreTransitions (Fired {before = MkSystemState ambient rows} ne ke (ORemove actor) ORemoveTag fired) rest)
              (installedAtFound ne actor (MkSystemState ambient rows) cell found))
            (exactProjectionByLookups found Refl (projectedFrame actor))) outside
