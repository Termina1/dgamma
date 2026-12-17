module DGamma.CP5ReachedProjectionSkip

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleDivert
import DGamma.CP4DeletionSelectedForeignLifecycleLeave
import DGamma.CP4DeletionSelectedOwn
import DGamma.CP4ProgressProgramBound
import DGamma.CP5ReachedProjectionAdvance
import DGamma.CP5ReachedProjectionPlan
import DGamma.CP5ReachedProjectionRows
import DGamma.CP5RetiredFlagEvaluationSpike
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

export
0 finalEpisodeTail :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {before, afterState, final : SystemState name key value world error} ->
  {edge : Transition before afterState} -> {rest : Transitions afterState final} ->
  FinalEpisodeAt ne ke actor (MoreTransitions edge rest) -> FinalEpisodeAt ne ke actor rest
finalEpisodeTail (MkFinalEpisodeAt (InstalledStep _ _ _ _ _ rest) active) = MkFinalEpisodeAt rest active

0 sameMetadataForLocalReplace :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) ->
  {source, destination : Registry name key value world error} ->
  RegistryLocalUpdate name key world error value ne actor source destination ->
  (old, next : Fiber name key value world error) ->
  lookupFiber @{ne} actor source = Just old -> lookupFiber @{ne} actor destination = Just next ->
  (fiberComponent old = fiberComponent next, fiberParent old = fiberParent next)
sameMetadataForLocalReplace ne actor (LocalInsert _ absent) old next oldFound nextFound =
  void (nothingIsNotJust (trans (sym absent) oldFound))
sameMetadataForLocalReplace ne actor {source} LocalDelete old next oldFound nextFound =
  void (nothingIsNotJust (trans (sym (lookupDeleteSelf @{ne} actor source)) nextFound))
sameMetadataForLocalReplace ne actor {source} (LocalReplace {oldFiber} {oldFound = prev} {staticComponent} {staticParent} new) old next oldFound nextFound =
  case justInjective (trans (sym prev) oldFound) of
    Refl => case justInjective (trans (sym (lookupReplacedFiber @{ne} actor oldFiber new source prev)) nextFound) of
      Refl => (sym staticComponent, sym staticParent)

||| Omit a lifecycle action outside the surviving episode. A native
||| lifecycle edge changes none of the dormant projection's static data.
export
0 omitLifecycleOwner :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} ->
  {before, afterState, final, projected : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) -> (life : isLifecycleAction action = True) ->
  (fires : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
  (tail : Transitions afterState final) ->
  CutProjection ne ke withdrawn (MoreTransitions {first = before} {middle = afterState} {finalState = final}
    (Fired {before} {afterState} ne ke action tag fires) tail) projected ->
  Not (FinalEpisodeAt ne ke (actionOwner action) tail) ->
  ProjectedRow withdrawn (actionOwner action) (FinalEpisodeAt ne ke (actionOwner action) tail)
    (lookupFiber @{ne} {name} {key} {world} {error} {value} (actionOwner action) (registry afterState))
    (lookupFiber @{ne} {name} {key} {world} {error} {value} (actionOwner action) (registry projected))
omitLifecycleOwner {name} {key} {world} {error} {value} ne ke {withdrawn} {before} {afterState} {final} {projected}
    action tag life fires tail frame closes =
  case lifecycleActorPresent ne ke action before afterState tag raw life of
    (old ** oldFound) => case rawLifecycleRetiredFlags name key world error value ne ke action life before afterState tag old oldFound raw of
      (next ** (newFound, flag)) => case sameMetadataForLocalReplace ne (actionOwner action)
        (systemRegistryUpdate (applyActionLocalUpdate ne ke action before afterState tag raw)) old next oldFound newFound of
          (code, parent) => projectedByLookups (sym newFound) Refl
            (carry old next (idleProjectionCong old next code parent (sym flag)) (projectedByLookups oldFound Refl (frame (actionOwner action))))
  where
    0 raw : applyAction @{ne} @{ke} action before = Just (tag, afterState)
    raw = checkedActionProjects ne ke action before afterState tag fires

    0 carry : (old, next : Fiber name key value world error) -> idleProjection old = idleProjection next ->
      {seen : Maybe (Fiber name key value world error)} ->
      ProjectedRow withdrawn (actionOwner action) (FinalEpisodeAt ne ke (actionOwner action) (MoreTransitions {first = before} {middle = afterState}
        {finalState = final} (Fired {before} {afterState} ne ke action tag fires) tail)) (Just old) seen ->
      ProjectedRow withdrawn (actionOwner action) (FinalEpisodeAt ne ke (actionOwner action) tail) (Just next) seen
    carry old next agrees (Withdrawn drops) = Withdrawn drops
    carry old next agrees (ProjectedIdle keeps _) = projectedByLookups Refl (cong Just (sym agrees)) (ProjectedIdle keeps closes)
    carry old next agrees (ProjectedLive _ runs _) = void (closes (finalEpisodeTail runs))

export
0 noFinalAfterLeave :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {before, afterState, final : SystemState name key value world error} -> {tail : Transitions afterState final} ->
  (tag : RuleTag) -> applyAction @{ne} @{ke} (LLeave actor) before = Just (tag, afterState) ->
  Not (FinalEpisodeAt ne ke actor tail)
noFinalAfterLeave {name} {key} {world} {error} {value} ne ke actor {before = MkSystemState ambient source} {afterState} tag raw kept =
  case foreignLeavePlanView ne ke actor ambient source tag afterState raw of
    MkLocatedForeignLeavePlanView owner found native => case foreignLeaveReplayData native of
      MkForeignLeaveReplayData component parent bit table inverse view _ _ _ exact =>
        finalEpisodeNotUnloading kept (replace {p = \state => unloadingEndpoint {name} {key} {world} {error} {value} @{ne} actor state = True} exact
          (rewrite lookupReplacedFiber @{ne} actor owner (MkFiber component parent bit table (Unloading inverse view Nothing)) source found in Refl))

export
0 noFinalAfterDivert :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {before, afterState, final : SystemState name key value world error} -> {tail : Transitions afterState final} ->
  (tag : RuleTag) -> applyAction @{ne} @{ke} (LDivert actor) before = Just (tag, afterState) ->
  Not (FinalEpisodeAt ne ke actor tail)
noFinalAfterDivert {name} {key} {world} {error} {value} ne ke actor {before = MkSystemState ambient source} {afterState} tag raw kept =
  case foreignDivertPlanView ne ke actor ambient source tag afterState raw of
    MkLocatedForeignDivertPlanView owner found native => case foreignDivertReplayData native of
      MkForeignDivertReplayData component parent bit table rest inverse view _ _ _ exact =>
        finalEpisodeNotUnloading kept (replace {p = \state => unloadingEndpoint {name} {key} {world} {error} {value} @{ne} actor state = True} exact
          (rewrite lookupReplacedFiber @{ne} actor owner (MkFiber component parent bit table (Unloading inverse view Nothing)) source found in Refl))

export
0 noFinalAfterUnload :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {before, afterState, final : SystemState name key value world error} -> {tail : Transitions afterState final} ->
  (tag : RuleTag) -> applyAction @{ne} @{ke} (LUnload actor) before = Just (tag, afterState) ->
  Not (FinalEpisodeAt ne ke actor tail)
noFinalAfterUnload ne ke actor {before} {afterState} tag raw kept =
  case lUnloadBoundary ne ke actor before afterState tag raw of
    (_, _, inactive) => uninhabited (trans (sym inactive) (installedTraceStart (finalEpisodeInstalled kept)))
