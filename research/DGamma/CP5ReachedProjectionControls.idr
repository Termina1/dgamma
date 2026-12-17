module DGamma.CP5ReachedProjectionControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP4DeletionSelectedOwn
import DGamma.CP4ParentSafety
import DGamma.CP5ReachedProjectionAdvance
import DGamma.CP5ReachedProjectionGuards
import DGamma.CP5ReachedProjectionPlan
import DGamma.CP5ReachedProjectionRows
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| O-Insert is rechecked on the smaller registry, with fresh name,
||| parent present and disjoint declaration checks proved separately.
export
0 reachedInsert :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  {before, afterState, final, projected : SystemState name key value world error} -> {original : Transitions before final} ->
  {withdrawn : List name} -> (tag : RuleTag) ->
  checkedApplyAction @{ne} @{ke} (OInsert actor parent component) before = Just (tag, afterState) ->
  CutProjection ne ke withdrawn original projected -> ParentSurvives withdrawn parent ->
  registryWellFormed @{ne} @{ke} projected = True -> worldState projected = worldState before ->
  (RecheckedOwnerStep ne ke (OInsert actor parent component) tag afterState projected, tag = OInsertTag)
reachedInsert {name} {key} {world} {error} {value} ne ke actor parent component {before = MkSystemState ambient source}
    {afterState} {projected} {original} {withdrawn} tag fires frame parentKept valid worldEq =
  fromPlan tag afterState (foreignInsertPlanView ne ke actor parent component ambient source tag afterState
    (checkedActionProjects ne ke (OInsert actor parent component) (MkSystemState ambient source) afterState tag fires))
  where
    0 fromPlan : (lTag : RuleTag) -> (lAfter : SystemState name key value world error) ->
      ForeignInsertPlanView name key world error value ne ke actor parent component ambient source lTag lAfter ->
      (RecheckedOwnerStep ne ke (OInsert actor parent component) lTag lAfter projected, lTag = OInsertTag)
    fromPlan _ _ (MkForeignInsertPlanView absent guards) =
      rebuild absent (freshProjected absent) (keepers guards)
      where
        0 keepers : parentPresent @{ne} {name} {key} {world} {error} {value} parent source &&
          provisionsDisjointFrom @{ke} {name} {value} {world} {error} (componentProvisions component) (bindings source) = True ->
          parentPresent @{ne} {name} {key} {world} {error} {value} parent (registry projected) &&
          provisionsDisjointFrom @{ke} {name} {value} {world} {error} (componentProvisions component) (bindings (registry projected)) = True
        keepers accepts =
          rewrite projectedParentPresent {projected} frame parent parentKept (boolAndLeft _ _ accepts) in
          projectedDisjoint {projected} frame (componentProvisions component) (boolAndRight _ _ accepts)

        0 freshProjected : lookupFiber @{ne} {name} {key} {world} {error} {value} actor source = Nothing -> lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry projected) = Nothing
        freshProjected missing = prove (replace
          {p = \seen => ProjectedRow withdrawn actor (FinalEpisodeAt ne ke actor original) seen
            (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry projected))} missing (frame actor))
          where
            0 prove : {seen : Maybe (Fiber name key value world error)} ->
              ProjectedRow withdrawn actor (FinalEpisodeAt ne ke actor original) Nothing seen -> seen = Nothing
            prove NeverPresent = Refl

        0 rebuild : (absentL : lookupFiber @{ne} {name} {key} {world} {error} {value} actor source = Nothing) ->
          (absentR : lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry projected) = Nothing) ->
          parentPresent @{ne} {name} {key} {world} {error} {value} parent (registry projected) &&
            provisionsDisjointFrom @{ke} {name} {value} {world} {error} (componentProvisions component) (bindings (registry projected)) = True ->
          (RecheckedOwnerStep ne ke (OInsert actor parent component) OInsertTag
            (MkSystemState ambient (insertBinding @{ne} actor (freshFiber component parent) source absentL)) projected,
           OInsertTag = OInsertTag)
        rebuild absentL absentR allowed = case setFreshFromAbsent ne actor (freshFiber component parent) (registry projected) absentR of
          (applied ** built) =>
            (MkRecheckedOwnerStep (MkSystemState (worldState projected) (coeffectAfter applied))
              (checkReachedRaw ne ke (OInsert actor parent component) OInsertTag projected _ valid
                (rewrite allowed in rewrite built in Refl)) worldEq
              (projectedByRuntimeLookups absentL applied built), Refl)
          where
            0 projectedByRuntimeLookups : (absence : lookupFiber @{ne} {name} {key} {world} {error} {value} actor source = Nothing) ->
              (applied : CoeffectApplied (registry projected)) ->
              (built : setFresh @{ne} actor (freshFiber component parent) (registry projected) = Just applied) ->
              RuntimeLookupImage
                (lookupFiber @{ne} {name} {key} {world} {error} {value} actor (insertBinding @{ne} actor (freshFiber component parent) source absence))
                (lookupFiber @{ne} {name} {key} {world} {error} {value} actor (coeffectAfter applied))
            projectedByRuntimeLookups absence applied built =
              rewrite lookupInserted @{ne} actor (freshFiber component parent) source absence in
              rewrite setFreshAfter ne actor (freshFiber component parent) (registry projected) applied built in
              rewrite lookupInserted @{ne} actor (freshFiber component parent) (registry projected)
                (setFreshAbsent ne actor (freshFiber component parent) (registry projected) applied built) in
              SamePresent (runtimeRowRefl (freshFiber component parent))

0 initialNoFinalEpisode :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {first, final : SystemState name key value world error} -> {suffix : Transitions first final} ->
  installedAt @{ne} actor first = False -> Not (FinalEpisodeAt ne ke actor suffix)
initialNoFinalEpisode stopped finalEpisode = uninhabited (trans (sym stopped) (installedTraceStart (finalEpisodeInstalled finalEpisode)))

||| O-Remove of a retained generation sees the same explicit retirement;
||| closing-runtime omission can only make it a clean inactive row. The
||| childless condition is established in the actual projected registry.
export
0 reachedRemove :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {before, afterState, final, projected : SystemState name key value world error} -> {original : Transitions before final} ->
  {withdrawn : List name} -> (tag : RuleTag) ->
  checkedApplyAction @{ne} @{ke} (ORemove actor) before = Just (tag, afterState) ->
  CutProjection ne ke withdrawn original projected -> Not (Elem actor withdrawn) ->
  registryWellFormed @{ne} @{ke} projected = True -> worldState projected = worldState before ->
  (RecheckedOwnerStep ne ke (ORemove actor) tag afterState projected, tag = ORemoveTag)
reachedRemove {name} {key} {world} {error} {value} ne ke actor {before = MkSystemState ambient source}
    {afterState} {projected} {original} {withdrawn} tag fires frame survives valid worldEq =
  fromPlan tag afterState (removeSuccessView ne ke actor ambient source tag afterState
    (checkedActionProjects ne ke (ORemove actor) (MkSystemState ambient source) afterState tag fires))
  where
    0 fromPlan : (lTag : RuleTag) -> (lAfter : SystemState name key value world error) ->
      RemoveSuccessView name key world error value ne actor ambient source lTag lAfter ->
      (RecheckedOwnerStep ne ke (ORemove actor) lTag lAfter projected, lTag = ORemoveTag)
    fromPlan _ _ (MkRemoveSuccessView (MkFiber component parent False table life) found accepts _) = void (uninhabited accepts)
    fromPlan _ _ (MkRemoveSuccessView (MkFiber component parent True table (Active _ _)) found accepts _) = void (uninhabited accepts)
    fromPlan _ _ (MkRemoveSuccessView (MkFiber component parent True table (Reloading _ _ _)) found accepts _) = void (uninhabited accepts)
    fromPlan _ _ (MkRemoveSuccessView (MkFiber component parent True table (Unloading _ _ _)) found accepts _) = void (uninhabited accepts)
    fromPlan _ _ (MkRemoveSuccessView cell@(MkFiber component parent True table (Inactive outcome)) found accepts childless) =
      (MkRecheckedOwnerStep (MkSystemState (worldState projected) (deleteBinding @{ne} actor (registry projected)))
        (checkReachedRaw ne ke (ORemove actor) ORemoveTag projected _ valid rebuilt) worldEq
        (rewrite lookupDeleteSelf @{ne} actor source in
         rewrite lookupDeleteSelf @{ne} actor (registry projected) in SameMissing), Refl)
      where
        0 there : lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry projected) =
          Just (MkFiber component parent True emptyOwned (Inactive Nothing))
        there = projectedIdleRead cell (replace
          {p = \seen => ProjectedRow withdrawn actor (FinalEpisodeAt ne ke actor original) seen
            (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry projected))} found (frame actor))
          survives (initialNoFinalEpisode (installedAtFound ne actor (MkSystemState ambient source) cell found))

        0 leaves : hasChild @{ne} {name} {key} {world} {error} {value} actor (registry projected) = False
        leaves = projectedChildless {projected} frame actor childless

        0 rebuilt : applyAction @{ne} @{ke} (ORemove actor) projected =
          Just (ORemoveTag, MkSystemState (worldState projected) (deleteBinding @{ne} actor (registry projected)))
        rebuilt = rewrite there in rewrite leaves in Refl

0 sameInstalledRetired : {name, key, world, error : Type} -> {value : key -> Type} ->
  (row : Fiber name key value world error) -> installed (fiberLifecycle row) = installed (fiberLifecycle (retireFiber row))
sameInstalledRetired (MkFiber _ _ _ _ _) = Refl

0 retireImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {l, r : Fiber name key value world error} -> RuntimeRowImage l r -> RuntimeRowImage (retireFiber l) (retireFiber r)
retireImage (SameRuntimeRow rows) = SameRuntimeRow rows

export
0 retireOwnProjection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {a, b : Type} ->
  (left, right : Fiber name key value world error) -> (a -> b) -> (b -> a) ->
  ProjectedRow withdrawn actor a (Just left) (Just right) ->
  ProjectedRow withdrawn actor b (Just (retireFiber left)) (Just (retireFiber right))
retireOwnProjection left right forward backward (ProjectedLive kept running image) =
  ProjectedLive kept (forward running) (retireImage image)
retireOwnProjection (MkFiber _ _ _ _ _) _ forward backward (ProjectedIdle kept no) = ProjectedIdle kept (no . backward)

||| Explicit O-Retire edits the retire bit in both rows and nothing else.
||| Its actual source and target observations carry either the exact live
||| runtime or the dormant row projection at the next suffix.
export
0 reachedRetire :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {before, afterState, final, projected : SystemState name key value world error} -> {withdrawn : List name} ->
  (tag : RuleTag) -> (fires : checkedApplyAction @{ne} @{ke} (ORetire actor) before = Just (tag, afterState)) ->
  (tail : Transitions afterState final) ->
  CutProjection ne ke withdrawn (MoreTransitions {first = before} {middle = afterState} {finalState = final}
    (Fired {before} {afterState} ne ke (ORetire actor) tag fires) tail) projected ->
  Not (Elem actor withdrawn) -> registryWellFormed @{ne} @{ke} projected = True -> worldState projected = worldState before ->
  (next : SystemState name key value world error **
    ( checkedApplyAction @{ne} @{ke} (ORetire actor) projected = Just (tag, next),
      worldState next = worldState afterState,
      ProjectedRow withdrawn actor (FinalEpisodeAt ne ke actor tail)
        (lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry afterState))
        (lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry next)), tag = ORetireTag ))
reachedRetire {name} {key} {world} {error} {value} ne ke actor {before = MkSystemState ambient source} {afterState} {final}
    {projected} {withdrawn} tag fires tail frame survives valid worldEq =
  fromPlan tag afterState fires tail frame (retireSuccessView ne ke actor ambient source tag afterState
    (checkedActionProjects ne ke (ORetire actor) (MkSystemState ambient source) afterState tag fires))
  where
    0 fromPlan : (lTag : RuleTag) -> (lAfter : SystemState name key value world error) ->
      (checked : checkedApplyAction @{ne} @{ke} (ORetire actor) (MkSystemState ambient source) = Just (lTag, lAfter)) ->
      (rest : Transitions lAfter final) ->
      CutProjection ne ke withdrawn (MoreTransitions {first = MkSystemState ambient source} {middle = lAfter} {finalState = final}
        (Fired {before = MkSystemState ambient source} {afterState = lAfter} ne ke (ORetire actor) lTag checked) rest) projected ->
      RetireSuccessView name key world error value ne actor ambient source lTag lAfter ->
      (next : SystemState name key value world error **
        ( checkedApplyAction @{ne} @{ke} (ORetire actor) projected = Just (lTag, next), worldState next = worldState lAfter,
          ProjectedRow withdrawn actor (FinalEpisodeAt ne ke actor rest)
            (lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry lAfter))
            (lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry next)), lTag = ORetireTag ))
    fromPlan _ _ checked rest rows (MkRetireSuccessView old found) =
      case projectedPresent old (replace {p = \seen => ProjectedRow withdrawn actor fromSource seen
        (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry projected))} found (rows actor)) survives of
        (there ** atProjected) => buildThere there atProjected
      where
        0 later : SystemState name key value world error
        later = MkSystemState ambient (replaceBinding @{ne} actor (retireFiber old) source)

        0 fromSource : Type
        fromSource = FinalEpisodeAt ne ke actor (MoreTransitions (Fired ne ke (ORetire actor) ORetireTag checked) rest)

        0 laterOwner : lookupFiber @{ne} actor (registry later) = Just (retireFiber old)
        laterOwner = lookupReplacedFiber @{ne} actor old (retireFiber old) source found

        0 unstep : fromSource -> FinalEpisodeAt ne ke actor rest
        unstep (MkFinalEpisodeAt (InstalledStep _ _ _ _ _ later) active) = MkFinalEpisodeAt later active

        0 step : FinalEpisodeAt ne ke actor rest -> fromSource
        step (MkFinalEpisodeAt installed active) = MkFinalEpisodeAt (InstalledStep (ORetire actor) ORetireTag checked rest
          (trans (installedAtFound ne actor (MkSystemState ambient source) old found)
            (trans (sameInstalledRetired old) (trans (sym (installedAtFound ne actor later (retireFiber old) laterOwner)) (installedTraceStart installed)))) installed) active

        0 buildThere : (there : Fiber name key value world error) -> lookupFiber @{ne} actor (registry projected) = Just there ->
          (next : SystemState name key value world error **
            ( checkedApplyAction @{ne} @{ke} (ORetire actor) projected = Just (ORetireTag, next), worldState next = worldState later,
              ProjectedRow withdrawn actor (FinalEpisodeAt ne ke actor rest)
                (lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry later))
                (lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry next)), ORetireTag = ORetireTag ))
        buildThere there atProjected =
          (MkSystemState (worldState projected) (replaceBinding @{ne} actor (retireFiber there) (registry projected)) **
            (checkReachedRaw ne ke (ORetire actor) ORetireTag projected _ valid (rewrite atProjected in Refl), worldEq,
             projectedByLookups (sym laterOwner)
               (sym (lookupReplacedFiber @{ne} actor there (retireFiber there) (registry projected) atProjected))
               (retireOwnProjection old there unstep step (projectedByLookups found atProjected (rows actor))), Refl))

0 moveYieldAcrossRows :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} ->
  {before, projected : SystemState name key value world error} -> {parent : name} -> {child : Component key value world error} ->
  (old : ParentRegistrationYield protocol ne parent child before) ->
  (dst : Fiber name key value world error) -> lookupFiber @{ne} parent (registry projected) = Just dst ->
  RuntimeRowImage (parentFiberAtYield old) dst ->
  (yielded : ParentRegistrationYield protocol ne parent child projected ** yieldTag yielded = yieldTag old)
moveYieldAcrossRows (MkParentRegistrationYield _ _ stage tail acc view shape belongs a b ranked childRanked tag yields entry)
    _ found (SameRuntimeRow _)=
  (MkParentRegistrationYield _ found stage tail acc view shape belongs a b ranked childRanked tag yields entry ** Refl)

||| Reauthenticate the actual parent's current iterator in the new cut. The
||| typed tag, catalogue equation and literal continuation are unchanged.
export
0 reachedRegistrationYield :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {before, final, projected : SystemState name key value world error} -> {suffix : Transitions before final} ->
  {parent : name} -> {child : Component key value world error} ->
  FinalRowImage ne ke suffix projected -> FinalEpisodeAt ne ke parent suffix ->
  (old : ParentRegistrationYield protocol ne parent child before) ->
  (yielded : ParentRegistrationYield protocol ne parent child projected ** yieldTag yielded = yieldTag old)
reachedRegistrationYield {name} {key} {world} {error} {value} {protocol} {ne} {ke} {projected} {parent} {child} frame kept old =
  rebuild (lookupFiber @{ne} parent (registry projected)) Refl
    (replace {p = \seen => RuntimeLookupImage seen (lookupFiber {name} {key} {world} {error} {value} @{ne} parent (registry projected))}
      (parentFoundAtYield old) (frame parent kept))
  where
    0 rebuild : (seen : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} parent (registry projected) = seen ->
      RuntimeLookupImage (Just (parentFiberAtYield old)) seen ->
      (yielded : ParentRegistrationYield protocol ne parent child projected ** yieldTag yielded = yieldTag old)
    rebuild _ found (SamePresent {r} image) = moveYieldAcrossRows old r found image
