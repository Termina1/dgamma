module DGamma.CP5ReachedProjectionRules

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4ParentSafety
import DGamma.CP4ProgressProgramBound
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5ReachedProjectionAdvance
import DGamma.CP5ReachedProjectionBegin
import DGamma.CP5ReachedProjectionControls
import DGamma.CP5ReachedProjectionGuards
import DGamma.CP5ReachedProjectionHead
import DGamma.CP5ReachedProjectionPlan
import DGamma.CP5ReachedProjectionRows
import DGamma.CP5ReachedProjectionSkip
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a retained generated birth needs information not local to the
||| row projection: its parent still belongs to the retained open episode.
||| The historical scan supplies this fact, never a successful replay.
public export
0 ReachedBirthScope :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (withdrawn : List name) ->
  {before, final : SystemState name key value world error} -> Transitions before final ->
  Action name key value world error -> Type
ReachedBirthScope ne ke withdrawn original (OInsert child (ChildOf parent) _) =
  Not (Elem child withdrawn) -> FinalEpisodeAt ne ke parent original
ReachedBirthScope _ _ _ _ _ = Unit

public export
0 EmptyIdleSeeds :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> SystemState name key value world error -> Type
EmptyIdleSeeds {name} {key} {world} {error} {value} ne source = (actor : name) ->
  (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry source) = Just cell ->
  installedAt @{ne} actor source = False -> bindings (ownedValues (fiberTable cell)) = []

||| Transform the source-side registration metadata into actual
||| target-side cursor provenance, or retain the literal root rank.
0 readReachedBirthLicense :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {before, afterState, final, projected : SystemState name key value world error} ->
  {original : Transitions before final} -> {tail : Transitions afterState final} -> {withdrawn : List name} ->
  (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  FinalRowImage ne ke original projected ->
  ((n : name) -> supportedActiveAt @{ne} n final = True -> Not (Elem n withdrawn)) ->
  Not (Elem actor withdrawn) -> ReachedBirthScope ne ke withdrawn original (OInsert actor parent component) ->
  RegistrationStepDiscipline protocol ne (OInsert actor parent component) before tail ->
  (ParentSurvives withdrawn parent, RegistrationStepProvenance protocol ne (OInsert actor parent component) projected)
readReachedBirthLicense actor Root component rows outside retained () rank = ((), rank)
readReachedBirthLicense actor (ChildOf parent) component rows outside retained scope (realYield, _) =
  ( outside parent (finalEpisodeActive (scope retained)), fst (reachedRegistrationYield rows (scope retained) realYield))

parameters {name, key, world, error : Type} {value : key -> Type}
           (ne : DecEq name) (ke : DecEq key) (protocol : RegistrationProtocol key value world error)
           (withdrawn : List name)
           {before, afterState, final, projected : SystemState name key value world error}
           (tail : Transitions afterState final)
           (wellFormed : registryWellFormed @{ne} @{ke} projected = True)
           (worldEq : worldState projected = worldState before)
           (worldStep : worldState afterState = worldState before)
           (outside : (actor : name) -> supportedActiveAt @{ne} actor final = True -> Not (Elem actor withdrawn))
  public export
  0 Source : (action : Action name key value world error) -> (tag : RuleTag) ->
    checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState) -> Transitions before final
  Source action tag fires = MoreTransitions {first = before} {middle = afterState} {finalState = final}
    (Fired {before} {afterState} ne ke action tag fires) tail

  public export
  0 FrameAt : (action : Action name key value world error) -> (tag : RuleTag) ->
    checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState) -> Type
  FrameAt action tag fires = CutProjection ne ke withdrawn (Source action tag fires) projected

  public export
  0 Head : Action name key value world error -> RuleTag -> Type
  Head action tag = ReachedProjectionHead ne ke protocol withdrawn tail projected action tag

  0 omitOwned : (action : Action name key value world error) -> (tag : RuleTag) ->
    (fires : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
    FrameAt action tag fires -> Elem (actionOwner action) withdrawn -> Not (KeepsNativeHead ne ke withdrawn tail action) -> Head action tag
  omitOwned action tag fires frame omitted notKept = skipProjectedHead ne ke action tag fires tail frame
    notKept (trans worldEq (sym worldStep))
    (projectedByLookups Refl (sym (omittedLookup omitted (frame (actionOwner action))))
      (omittedAtNewLookup (lookupFiber @{ne} (actionOwner action) (registry afterState)) omitted))

  0 omitLife : (action : Action name key value world error) -> (tag : RuleTag) ->
    (fires : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
    FrameAt action tag fires -> isLifecycleAction action = True ->
    Not (FinalEpisodeAt ne ke (actionOwner action) tail) -> Not (KeepsNativeHead ne ke withdrawn tail action) -> Head action tag
  omitLife action tag fires frame lifecycle closing notKept = skipProjectedHead ne ke action tag fires tail frame
    notKept (trans worldEq (sym worldStep)) (omitLifecycleOwner ne ke action tag lifecycle fires tail frame closing)

  0 keepLive : (action : Action name key value world error) -> (tag : RuleTag) ->
    (fires : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
    FrameAt action tag fires -> RegistrationStepProvenance protocol ne action projected -> cursorSafeLabel action tag = True ->
    FinalEpisodeAt ne ke (actionOwner action) tail -> KeepsNativeHead ne ke withdrawn tail action -> RecheckedOwnerStep ne ke action tag afterState projected -> Head action tag
  keepLive action tag fires frame license safe retained policy rebuilt =
    keepProjectedHead ne ke action tag fires tail frame license safe policy (projectedNext rebuilt) (projectedChecked rebuilt)
      (projectedNextWorld rebuilt) (liveProjectedOwner (outside (actionOwner action) (finalEpisodeActive retained)) retained (projectedNextOwner rebuilt))

  0 projectBeginHead : (actor : name) -> (tag : RuleTag) ->
    (fires : checkedApplyAction @{ne} @{ke} (LBegin actor) before = Just (tag, afterState)) ->
    FrameAt (LBegin actor) tag fires -> AlignedTransitions name key world error value ne ke tail ->
    quiet @{ne} @{ke} final = True -> EmptyIdleSeeds ne before -> Head (LBegin actor) tag
  projectBeginHead actor tag fires frame aligned quietEnd seeds =
    case decideFinalEpisodeAt ne ke actor aligned of
      No closed => omitLife (LBegin actor) tag fires frame Refl closed closed
      Yes retained => case lBeginBoundary ne ke actor before afterState tag fires of
        (atTag, stopped, _) => confirm tag fires frame atTag stopped retained
    where
      0 confirm : (t : RuleTag) -> (checked : checkedApplyAction @{ne} @{ke} (LBegin actor) before = Just (t, afterState)) ->
        FrameAt (LBegin actor) t checked -> t = LBeginTag -> installedAt @{ne} actor before = False ->
        FinalEpisodeAt ne ke actor tail -> Head (LBegin actor) t
      confirm LBeginTag checked current Refl stopped retained =
        keepLive (LBegin actor) LBeginTag checked current () Refl retained retained
          (reachedBegin ne ke actor {projected} (MkBeginStep checked) tail aligned retained quietEnd wellFormed worldEq
            (projectedFinalRowImage current outside) (idleRead checked current stopped retained) (\cell, found => seeds actor cell found stopped))
        where
          0 idleRead : (fired : checkedApplyAction @{ne} @{ke} (LBegin actor) before = Just (LBeginTag, afterState)) ->
            FrameAt (LBegin actor) LBeginTag fired -> installedAt @{ne} actor before = False -> FinalEpisodeAt ne ke actor tail ->
            (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry before) = Just cell ->
            lookupFiber @{ne} actor (registry projected) = Just (idleProjection cell)
          idleRead fired source wasIdle retained cell found = projectedIdleRead cell
            (projectedByLookups found Refl (source actor)) (outside actor (finalEpisodeActive retained))
            (\kept => uninhabited (trans (sym wasIdle) (installedTraceStart (finalEpisodeInstalled kept))))

  0 projectAdvanceHead : (actor : name) -> (tag : RuleTag) ->
    (fires : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, afterState)) ->
    FrameAt (LAdvance actor) tag fires -> AlignedTransitions name key world error value ne ke tail ->
    registryWellFormed @{ne} @{ke} before = True -> quiet @{ne} @{ke} final = True -> Head (LAdvance actor) tag
  projectAdvanceHead actor tag fires frame aligned sourceValid quietEnd =
    case decideFinalEpisodeAt ne ke actor aligned of
      No closed => omitLife (LAdvance actor) tag fires frame Refl closed closed
      Yes retained => rebuild retained (MkFinalEpisodeAt (InstalledStep (LAdvance actor) tag fires tail
        (lAdvanceStartsInstalled ne ke actor before afterState tag (checkedActionProjects ne ke (LAdvance actor) before afterState tag fires))
        (finalEpisodeInstalled retained)) (finalEpisodeActive retained))
    where
      0 safeTag : {t : RuleTag} -> Either (t = LIterTag) (t = LFinishTag) -> cursorSafeLabel (LAdvance {name} {key} {world} {error} {value} actor) t = True
      safeTag (Left same) = replace {p = \t => cursorSafeLabel (LAdvance {name} {key} {world} {error} {value} actor) t = True} (sym same) Refl
      safeTag (Right same) = replace {p = \t => cursorSafeLabel (LAdvance {name} {key} {world} {error} {value} actor) t = True} (sym same) Refl

      0 rebuild : FinalEpisodeAt ne ke actor tail -> FinalEpisodeAt ne ke actor (Source (LAdvance actor) tag fires) -> Head (LAdvance actor) tag
      rebuild retained fromHere = case reachedAdvance ne ke actor {projected} tag fires retained
        (Source (LAdvance actor) tag fires) (AlignedStep (LAdvance actor) tag fires tail aligned)
        fromHere (projectedFinalRowImage frame outside) sourceValid wellFormed quietEnd worldEq of
          (replayed, atTag) => keepLive (LAdvance actor) tag fires frame () (safeTag atTag) retained retained replayed

  0 projectInsertHead : (actor : name) -> (parent : Parent name) -> (component : Component key value world error) -> (tag : RuleTag) ->
    (fires : checkedApplyAction @{ne} @{ke} (OInsert actor parent component) before = Just (tag, afterState)) ->
    FrameAt (OInsert actor parent component) tag fires ->
    ReachedBirthScope ne ke withdrawn (Source (OInsert actor parent component) tag fires) (OInsert actor parent component) ->
    RegistrationStepDiscipline protocol ne (OInsert actor parent component) before tail -> Head (OInsert actor parent component) tag
  projectInsertHead actor parent component tag fires frame scope licensed =
    case isElem @{ne} actor withdrawn of
      Yes omitted => omitOwned (OInsert actor parent component) tag fires frame omitted (\no => no omitted)
      No kept => case readReachedBirthLicense actor parent component (projectedFinalRowImage frame outside) outside kept scope licensed of
        (parentKept, actual) => case reachedInsert ne ke actor parent component {projected} tag fires frame parentKept wellFormed worldEq of
          (replayed, _) => build kept actual replayed
    where
      0 build : Not (Elem actor withdrawn) -> RegistrationStepProvenance protocol ne (OInsert actor parent component) projected ->
        RecheckedOwnerStep ne ke (OInsert actor parent component) tag afterState projected -> Head (OInsert actor parent component) tag
      build kept actual replayed = keepProjectedHead ne ke (OInsert actor parent component) tag fires tail frame actual Refl kept
        (projectedNext replayed) (projectedChecked replayed) (projectedNextWorld replayed)
        (projectedByLookups (sym here) (sym there) (ProjectedIdle kept noEpisode))
        where
          0 here : lookupFiber @{ne} actor (registry afterState) = Just (freshFiber component parent)
          here = oInsertResultLookup ne ke actor parent component before afterState tag
            (checkedActionProjects ne ke (OInsert actor parent component) before afterState tag fires)

          0 there : lookupFiber @{ne} actor (registry (projectedNext replayed)) = Just (freshFiber component parent)
          there = oInsertResultLookup ne ke actor parent component projected (projectedNext replayed) tag
            (checkedActionProjects ne ke (OInsert actor parent component) projected (projectedNext replayed) tag (projectedChecked replayed))

          0 noEpisode : Not (FinalEpisodeAt ne ke actor tail)
          noEpisode retained = uninhabited (trans (sym (installedAtFound ne actor afterState (freshFiber component parent) here))
            (installedTraceStart (finalEpisodeInstalled retained)))

  0 projectRemoveHead : (actor : name) -> (tag : RuleTag) ->
    (fires : checkedApplyAction @{ne} @{ke} (ORemove actor) before = Just (tag, afterState)) ->
    FrameAt (ORemove actor) tag fires -> Head (ORemove actor) tag
  projectRemoveHead actor tag fires frame = case isElem @{ne} actor withdrawn of
    Yes omitted => omitOwned (ORemove actor) tag fires frame omitted (\no => no omitted)
    No kept => case reachedRemove ne ke actor {projected} tag fires frame kept wellFormed worldEq of
      (replayed, _) => build kept replayed
    where
      0 build : Not (Elem actor withdrawn) -> RecheckedOwnerStep ne ke (ORemove actor) tag afterState projected -> Head (ORemove actor) tag
      build kept replayed = keepProjectedHead ne ke (ORemove actor) tag fires tail frame () Refl kept
        (projectedNext replayed) (projectedChecked replayed) (projectedNextWorld replayed)
        (projectedByLookups
          (sym (removeTargetIsAbsent ne ke actor before afterState tag (checkedActionProjects ne ke (ORemove actor) before afterState tag fires)))
          (sym (removeTargetIsAbsent ne ke actor projected (projectedNext replayed) tag
            (checkedActionProjects ne ke (ORemove actor) projected (projectedNext replayed) tag (projectedChecked replayed)))) NeverPresent)

  0 projectRetireHead : (actor : name) -> (tag : RuleTag) ->
    (fires : checkedApplyAction @{ne} @{ke} (ORetire actor) before = Just (tag, afterState)) ->
    FrameAt (ORetire actor) tag fires -> Head (ORetire actor) tag
  projectRetireHead actor tag fires frame = case isElem @{ne} actor withdrawn of
    Yes omitted => omitOwned (ORetire actor) tag fires frame omitted (\no => no omitted)
    No kept => case reachedRetire ne ke actor {projected} tag fires tail frame kept wellFormed worldEq of
      (next ** (checked, ambient, owner, _)) => keepProjectedHead ne ke (ORetire actor) tag fires tail frame () Refl kept next checked ambient owner

  ||| One Table-1 case split, run by the structural original-tape traversal.
  ||| Its only birth scope premise is the authentic retained parent episode.
  export
  0 projectReachedHead : (action : Action name key value world error) -> (tag : RuleTag) ->
    (fires : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
    FrameAt action tag fires -> AlignedTransitions name key world error value ne ke tail ->
    registryWellFormed @{ne} @{ke} before = True -> quiet @{ne} @{ke} final = True -> EmptyIdleSeeds ne before ->
    ReachedBirthScope ne ke withdrawn (Source action tag fires) action ->
    RegistrationStepDiscipline protocol ne action before tail -> Head action tag
  projectReachedHead (OInsert actor parent component) tag fires frame _ _ _ _ scope license =
    projectInsertHead actor parent component tag fires frame scope license
  projectReachedHead (ORetire actor) tag fires frame _ _ _ _ _ _ = projectRetireHead actor tag fires frame
  projectReachedHead (ORemove actor) tag fires frame _ _ _ _ _ _ = projectRemoveHead actor tag fires frame
  projectReachedHead (LBegin actor) tag fires frame aligned _ quietEnd seeds _ _ = projectBeginHead actor tag fires frame aligned quietEnd seeds
  projectReachedHead (LAdvance actor) tag fires frame aligned valid quietEnd _ _ _ = projectAdvanceHead actor tag fires frame aligned valid quietEnd
  projectReachedHead (LDivert actor) tag fires frame _ _ _ _ _ _ = omitLife (LDivert actor) tag fires frame Refl
    (noFinalAfterDivert ne ke actor tag (checkedActionProjects ne ke (LDivert actor) before afterState tag fires)) id
  projectReachedHead (LLeave actor) tag fires frame _ _ _ _ _ _ = omitLife (LLeave actor) tag fires frame Refl
    (noFinalAfterLeave ne ke actor tag (checkedActionProjects ne ke (LLeave actor) before afterState tag fires)) id
  projectReachedHead (LUnload actor) tag fires frame _ _ _ _ _ _ = omitLife (LUnload actor) tag fires frame Refl
    (noFinalAfterUnload ne ke actor tag (checkedActionProjects ne ke (LUnload actor) before afterState tag fires)) id
