module DGamma.CP5ExactProjectedOmit

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedOwn
import DGamma.CP4DeletionSelectedForeignLifecycleLeave
import DGamma.CP4DeletionSelectedForeignLifecycleDivert
import DGamma.CP4ProgressProgramBound
import DGamma.CP5ExactFinalMask
import DGamma.CP5ExactProjectedRows
import DGamma.CP5RetiredFlagEvaluationSpike
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

0 sameMetadataForLocalReplace :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> {source, destination : Registry name key value world error} ->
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

0 sameDormantMeta : {name, key, world, error : Type} -> {value : key -> Type} ->
  (old, next : Fiber name key value world error) -> fiberComponent old = fiberComponent next -> fiberParent old = fiberParent next ->
  retired old = retired next -> exactIdleCell old = exactIdleCell next
sameDormantMeta (MkFiber _ _ _ _ _) (MkFiber _ _ _ _ _) Refl Refl Refl = Refl

0 omitNativeMask : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {before, next, final : SystemState name key value world error} ->
  (edge : Transition before next) -> (tail : Transitions next final) -> (actor : name) ->
  exactFinalMask ne tail actor = False -> exactFinalMask ne (MoreTransitions edge tail) actor = False
omitNativeMask ne {before} edge tail actor dropped = rewrite dropped in andFalse (installedAt @{ne} actor before)
  where
    0 andFalse : (b : Bool) -> (b && False) = False
    andFalse False = Refl
    andFalse True = Refl

0 carryDormantMeta : {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {seen : Maybe (Fiber name key value world error)} ->
  (old, next : Fiber name key value world error) -> exactIdleCell old = exactIdleCell next ->
  ExactProjectedRow withdrawn actor False (Just old) seen -> ExactProjectedRow withdrawn actor False (Just next) seen
carryDormantMeta old next same row = case row of
  ExactBirthOmitted omitted => ExactBirthOmitted omitted
  ExactIdleRow keep => case next of
    MkFiber _ _ _ _ _ => exactProjectionByLookups Refl (cong Just (sym same)) (ExactIdleRow keep)

||| Omit an actual lifecycle edge of a temporary episode. Its declaration
||| and retirement metadata persist, and the projected owner remains idle
||| or already omitted. In particular no native unload is replayed.
export
0 exactOmitLifecycle : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} ->
  {before, afterState, final, projected : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) -> (life : isLifecycleAction action = True) ->
  (fires : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
  (tail : Transitions afterState final) ->
  ExactCutProjection ne withdrawn (MoreTransitions (Fired {before} {afterState} ne ke action tag fires) tail) projected ->
  exactFinalMask ne tail (actionOwner action) = False ->
  ExactProjectedRow {name} {key} {world} {error} {value} withdrawn (actionOwner action) (exactFinalMask ne tail (actionOwner action))
    (lookupFiber {name} {key} {world} {error} {value} @{ne} (actionOwner action) (registry afterState))
    (lookupFiber {name} {key} {world} {error} {value} @{ne} (actionOwner action) (registry projected))
exactOmitLifecycle {name} {key} {world} {error} {value} ne ke {withdrawn} {before} {afterState} {projected}
    action tag life fires tail frame closes =
  case lifecycleActorPresent ne ke action before afterState tag raw life of
    (old ** oldFound) => case rawLifecycleRetiredFlags name key world error value ne ke action life before afterState tag old oldFound raw of
      (next ** (newFound, flag)) => case sameMetadataForLocalReplace ne (actionOwner action)
        (systemRegistryUpdate (applyActionLocalUpdate ne ke action before afterState tag raw)) old next oldFound newFound of
          (code, parent) => replace {p = \bit => ExactProjectedRow {name} {key} {world} {error} {value} withdrawn (actionOwner action) bit
            (lookupFiber @{ne} (actionOwner action) (registry afterState)) (lookupFiber @{ne} (actionOwner action) (registry projected))}
            (sym closes) (exactProjectionByLookups (sym newFound) Refl
              (carryDormantMeta old next (sameDormantMeta old next code parent (sym flag))
                (replace {p = \bit => ExactProjectedRow {name} {key} {world} {error} {value} withdrawn (actionOwner action) bit (Just old)
                  (lookupFiber @{ne} (actionOwner action) (registry projected))}
                  (omitNativeMask ne (Fired ne ke action tag fires) tail (actionOwner action) closes)
                  (exactProjectionByLookups oldFound Refl (frame (actionOwner action))))))
  where
    0 raw : applyAction @{ne} @{ke} action before = Just (tag, afterState)
    raw = checkedActionProjects ne ke action before afterState tag fires

0 noMaskUnloading : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> {before, final : SystemState name key value world error} ->
  {suffix : Transitions before final} -> AlignedTransitions name key world error value ne ke suffix ->
  unloadingEndpoint @{ne} actor before = True -> exactFinalMask ne suffix actor = False
noMaskUnloading ne ke actor {suffix} aligned unloads with (exactFinalMask ne suffix actor) proof bit
  noMaskUnloading ne ke actor aligned unloads | True = void (exactMaskNoUnloading actor aligned bit unloads)
  noMaskUnloading ne ke actor aligned unloads | False = Refl

export
0 exactMaskAfterLeave : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {before, afterState, final : SystemState name key value world error} -> {tail : Transitions afterState final} ->
  (tag : RuleTag) -> applyAction @{ne} @{ke} (LLeave actor) before = Just (tag, afterState) ->
  AlignedTransitions name key world error value ne ke tail -> exactFinalMask ne tail actor = False
exactMaskAfterLeave {name} {key} {world} {error} {value} ne ke actor {before = MkSystemState ambient source} {afterState} tag raw aligned =
  case foreignLeavePlanView ne ke actor ambient source tag afterState raw of
    MkLocatedForeignLeavePlanView owner found native => case foreignLeaveReplayData native of
      MkForeignLeaveReplayData component parent bit table inverse view _ _ _ exact =>
        noMaskUnloading ne ke actor aligned (replace {p = \state => unloadingEndpoint {name} {key} {world} {error} {value} @{ne} actor state = True} exact
          (rewrite lookupReplacedFiber @{ne} actor owner (MkFiber component parent bit table (Unloading inverse view Nothing)) source found in Refl))

export
0 exactMaskAfterDivert : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {before, afterState, final : SystemState name key value world error} -> {tail : Transitions afterState final} ->
  (tag : RuleTag) -> applyAction @{ne} @{ke} (LDivert actor) before = Just (tag, afterState) ->
  AlignedTransitions name key world error value ne ke tail -> exactFinalMask ne tail actor = False
exactMaskAfterDivert {name} {key} {world} {error} {value} ne ke actor {before = MkSystemState ambient source} {afterState} tag raw aligned =
  case foreignDivertPlanView ne ke actor ambient source tag afterState raw of
    MkLocatedForeignDivertPlanView owner found native => case foreignDivertReplayData native of
      MkForeignDivertReplayData component parent bit table rest inverse view _ _ _ exact =>
        noMaskUnloading ne ke actor aligned (replace {p = \state => unloadingEndpoint {name} {key} {world} {error} {value} @{ne} actor state = True} exact
          (rewrite lookupReplacedFiber @{ne} actor owner (MkFiber component parent bit table (Unloading inverse view Nothing)) source found in Refl))
