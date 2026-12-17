module DGamma.CP5ReachedProjectionHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCursor
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.CP5ReachedProjectionAdvance
import DGamma.CP5ReachedProjectionPlan
import DGamma.CP5ReachedProjectionRows
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact retention policy at an actual source edge. All ordinary controls
||| of an omitted registration are omitted too. Lifecycle steps are the
||| Begin and Advances of the supported, continuously installed suffix.
public export
0 KeepsNativeHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (withdrawn : List name) ->
  {afterState, final : SystemState name key value world error} -> Transitions afterState final ->
  Action name key value world error -> Type
KeepsNativeHead ne ke withdrawn tail (OInsert actor _ _) = Not (Elem actor withdrawn)
KeepsNativeHead ne ke withdrawn tail (ORetire actor) = Not (Elem actor withdrawn)
KeepsNativeHead ne ke withdrawn tail (ORemove actor) = Not (Elem actor withdrawn)
KeepsNativeHead ne ke withdrawn tail (LBegin actor) = FinalEpisodeAt ne ke actor tail
KeepsNativeHead ne ke withdrawn tail (LAdvance actor) = FinalEpisodeAt ne ke actor tail
KeepsNativeHead ne ke withdrawn tail (LLeave _) = Void
KeepsNativeHead ne ke withdrawn tail (LDivert _) = Void
KeepsNativeHead ne ke withdrawn tail (LUnload _) = Void

||| One step of the reachable restriction. If kept, the real transition has
||| the source action/tag and a license from its own target-tape source.
public export
data ReachedProjectionHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (withdrawn : List name) -> {afterState, final : SystemState name key value world error} ->
  (tail : Transitions afterState final) -> (projected : SystemState name key value world error) ->
  Action name key value world error -> RuleTag -> Type where
  ProjectionSkips :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {withdrawn : List name} -> {afterState, final, projected : SystemState name key value world error} ->
    {tail : Transitions afterState final} -> {action : Action name key value world error} -> {tag : RuleTag} ->
    (0 omitted : Not (KeepsNativeHead ne ke withdrawn tail action)) ->
    (0 frame : CutProjection ne ke withdrawn tail projected) ->
    (0 ambient : worldState projected = worldState afterState) ->
    ReachedProjectionHead ne ke protocol withdrawn tail projected action tag
  ProjectionKeeps :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {withdrawn : List name} -> {afterState, final, projected : SystemState name key value world error} ->
    {tail : Transitions afterState final} -> {action : Action name key value world error} -> {tag : RuleTag} ->
    (next : SystemState name key value world error) ->
    (0 checked : checkedApplyAction @{ne} @{ke} action projected = Just (tag, next)) ->
    (0 license : RegistrationStepProvenance protocol ne action projected) ->
    (0 safe : cursorSafeLabel action tag = True) ->
    (0 kept : KeepsNativeHead ne ke withdrawn tail action) ->
    (0 frame : CutProjection ne ke withdrawn tail next) ->
    (0 ambient : worldState next = worldState afterState) ->
    ReachedProjectionHead ne ke protocol withdrawn tail projected action tag

export
0 skipProjectedHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {protocol : RegistrationProtocol key value world error} ->
  {withdrawn : List name} -> {before, afterState, final, projected : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (fires : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
  (tail : Transitions afterState final) ->
  CutProjection ne ke withdrawn (MoreTransitions {first = before} {middle = afterState} {finalState = final} (Fired {before} {afterState} ne ke action tag fires) tail) projected ->
  Not (KeepsNativeHead ne ke withdrawn tail action) -> worldState projected = worldState afterState ->
  ProjectedRow withdrawn (actionOwner action) (FinalEpisodeAt ne ke (actionOwner action) tail)
    (lookupFiber @{ne} {name} {key} {world} {error} {value} (actionOwner action) (registry afterState))
    (lookupFiber @{ne} {name} {key} {world} {error} {value} (actionOwner action) (registry projected)) ->
  ReachedProjectionHead ne ke protocol withdrawn tail projected action tag
skipProjectedHead ne ke action tag fires tail earlier dropped ambient own = ProjectionSkips dropped
  (advanceCutProjection ne ke action tag fires tail earlier (\_,_ => Refl) own) ambient

export
0 keepProjectedHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {protocol : RegistrationProtocol key value world error} ->
  {withdrawn : List name} -> {before, afterState, final, projected : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (fires : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
  (tail : Transitions afterState final) ->
  CutProjection ne ke withdrawn (MoreTransitions {first = before} {middle = afterState} {finalState = final} (Fired {before} {afterState} ne ke action tag fires) tail) projected ->
  RegistrationStepProvenance protocol ne action projected -> cursorSafeLabel action tag = True ->
  KeepsNativeHead ne ke withdrawn tail action ->
  (next : SystemState name key value world error) -> (checked : checkedApplyAction @{ne} @{ke} action projected = Just (tag, next)) ->
  worldState next = worldState afterState ->
  ProjectedRow withdrawn (actionOwner action) (FinalEpisodeAt ne ke (actionOwner action) tail)
    (lookupFiber @{ne} {name} {key} {world} {error} {value} (actionOwner action) (registry afterState))
    (lookupFiber @{ne} {name} {key} {world} {error} {value} (actionOwner action) (registry next)) ->
  ReachedProjectionHead ne ke protocol withdrawn tail projected action tag
keepProjectedHead ne ke {projected} action tag fires tail earlier license safe kept next checked ambient own =
  ProjectionKeeps next checked license safe kept
    (advanceCutProjection ne ke action tag fires tail earlier
      (\actor, distinct => sym (l3r48CheckedForeignLookup ne ke actor projected next action tag checked distinct)) own) ambient

||| Active post-edge totality transports along the genuine owner projection;
||| an erased closing episode or an inserted dormant row is not Active.
export
0 projectedBoundaryTotal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {withdrawn : List name} -> {actor : name} -> {kept : Type} ->
  {old, next : Maybe (Fiber name key value world error)} ->
  ProjectedRow withdrawn actor kept old next ->
  ((cell : Fiber name key value world error) -> old = Just cell -> isActive (fiberLifecycle cell) = True -> ActiveFiberProvidesAll ke cell) ->
  (cell : Fiber name key value world error) -> next = Just cell -> isActive (fiberLifecycle cell) = True -> ActiveFiberProvidesAll ke cell
projectedBoundaryTotal NeverPresent original cell found active = void (nothingIsNotJust found)
projectedBoundaryTotal (Withdrawn _) original cell found active = void (nothingIsNotJust found)
projectedBoundaryTotal {name} {key} {world} {error} {value} (ProjectedIdle {row} _ _) original _ Refl active = void (uninhabited (trans (sym (idleNotActive row)) active))
  where
    0 idleNotActive : (fiber : Fiber name key value world error) -> isActive (fiberLifecycle (idleProjection fiber)) = False
    idleNotActive (MkFiber _ _ _ _ _) = Refl
projectedBoundaryTotal {ke} (ProjectedLive _ _ (SameRuntimeRow {l = MkOwnedTable (MkCoeffectContext entries _) _}
    {r = MkOwnedTable (MkCoeffectContext other _) _} rows)) original _ Refl active = \wanted, declared =>
  trans (sym (cong (isJust . lookupEntries @{ke} wanted) rows)) (original _ Refl active wanted declared)
