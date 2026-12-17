module DGamma.CP5ExactPhysicalInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedDeletedOrchestration
import DGamma.CP4ParentSafety
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5GuardLegalIndependent
import DGamma.CP5L3R51OccursAfterAppend
import DGamma.CP5L3R56InactiveOwnProjection
import DGamma.CP5L3R58AdvanceSplit
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62BeginInventory
import DGamma.CP5L3R62CarryOff
import DGamma.CP5L3R62CloseInventory
import DGamma.CP5L3R62DivertInventory
import DGamma.CP5L3R62FrameInventory
import DGamma.CP5L3R62InitialInventory
import DGamma.CP5L3R62InsertInventory
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R62LeaveInventory
import DGamma.CP5L3R62ProgramAt
import DGamma.CP5L3R62RetireInventory
import DGamma.CP5L3R63AdvanceInventory
import DGamma.Effects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Observation on reached native cuts, and the ownership frame of pure
||| paper forwards. The latter is not a guard or native replay property.
public export
record ExactPhysicalObservation {name, key, world, error, gamma : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key}
  {first, last : SystemState name key value world error} {whole : Transitions first last}
  {stage : name -> Type} {effect : (actor : name) -> stage actor -> EffFn gamma}
  (model : ExactPhysicalRealization ne ke whole stage effect) where
  constructor MkExactPhysicalObservation
  observePhysical : gamma -> EffectState name key value world
  0 observeReached : {0 cut : SystemState name key value world error} -> GuardLegalCut ne ke whole cut ->
    EffectStateRelated ke (projectEffectState @{ne} cut) (observePhysical (encodePhysical model cut))
  0 observeForeignForward : (label : L3R61Forward whole) -> (owner : name) -> Not (forwardActor label = owner) ->
    (s : gamma) -> bindings (effectTables (observePhysical (letterForward effect
      (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model) label) s)) owner) =
    bindings (effectTables (observePhysical s) owner)

0 noOwnerWordFrames : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> (obs : ExactPhysicalObservation model) ->
  (owner : name) -> {letters, complement : List (L3R61Forward whole)} -> L3R61Partition owner letters [] complement ->
  (s : gamma) -> bindings (effectTables (observePhysical obs (runExactLetters effect
    (map (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model)) letters) s)) owner) =
  bindings (effectTables (observePhysical obs s) owner)
noOwnerWordFrames model obs owner L3R61PartitionNil s = Refl
noOwnerWordFrames {effect} model obs owner (L3R61PartitionOther {head} apart tail) s =
  trans (noOwnerWordFrames model obs owner tail
    (letterForward effect (exactPhysicalLetter (encodePhysical model) (stageAtPhysical model) head) s))
    (observeForeignForward obs head owner apart s)

0 absentOwnerSelectsNone : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, cut, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {physical : Transitions first cut} -> {owner : name} ->
  {selected : List (L3R61Forward whole)} -> L3R62ActorAt ne ke owner whole physical selected ->
  installedAt @{ne} owner cut = False -> selected = []
absentOwnerSelectsNone (L3R62Off _ _ _ _ _ _) _ = Refl
absentOwnerSelectsNone {ne} {owner} {cut} (L3R62On _ _ _ _ _ {component} {parent} {bit} {table} {life}
    found program _ _) inactive = void (uninhabited (trans (sym inactive)
      (trans (installedAtFound ne owner cut (MkFiber component parent bit table life) found) (live program))))
  where
    0 live : {name, key, world, error : Type} -> {value : key -> Type} ->
      {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
      {component : Component key value world error} -> {letters : List (L3R61Forward whole)} ->
      {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      {life : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)} ->
      L3R62ProgramAt {name} {whole} component letters undo life -> installed life = True
    live (L3R62Reloading _ _ _ _ _ _) = Refl
    live (L3R62Active _ _ _) = Refl
    live (L3R62Unloading _ _ _ _ _ _) = Refl

||| A real uninstalled source has no retained letters of its own. Its
||| owner row is still empty by the foreign frame of the surviving word.
export
0 exactUninstalledRow : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, cut, last : SystemState name key value world error} ->
  {whole : Transitions first last} -> {physical : Transitions first cut} -> {letters : List (L3R61Forward whole)} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> (obs : ExactPhysicalObservation model) ->
  ExactIteratorPairwise name gamma stage effect ->
  (0 empty : bindings (registry first) = []) -> GuardLegalCut ne ke whole cut ->
  L3R62Inventory ne ke whole physical letters -> (owner : name) -> installedAt @{ne} owner cut = False ->
  bindings (effectTables (projectEffectState @{ne} cut) owner) = []
exactUninstalledRow {ne} {first} {cut} model obs laws empty reached inventory owner inactive =
  case actorInventory inventory owner of
    (own ** remaining ** (partitioned, at)) => case absentOwnerSelectsNone at inactive of
      Refl => case exactFoldPhysicalPrefix model laws (prefixPlan inventory) of
        (_, reads) => trans (tablesExact (observeReached obs reached) owner)
          (trans (sym (cong (\g => bindings (effectTables (observePhysical obs g) owner)) reads))
            (trans (noOwnerWordFrames model obs owner partitioned (encodePhysical model first))
              (trans (sym (tablesExact (observeReached obs GuardOrigin) owner)) (initialEmpty first empty))))
  where
    0 initialEmpty : (s : SystemState name key value world error) -> bindings (registry s) = [] ->
      bindings (effectTables (projectEffectState @{ne} s) owner) = []
    initialEmpty (MkSystemState _ (MkCoeffectContext [] _)) _ = Refl
    initialEmpty (MkSystemState _ (MkCoeffectContext (_ :: _) _)) Refl impossible

0 exactRemoveInventory :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> (obs : ExactPhysicalObservation model) ->
  ExactIteratorPairwise name gamma stage effect -> (0 empty : bindings (registry first) = []) ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (tag : RuleTag) -> (0 checked : checkedApplyAction @{ne} @{ke} (ORemove actor) before = Just (tag, afterState)) ->
  (0 remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired ne ke (ORemove actor) tag checked) remaining) = whole) ->
  GuardLegalCut ne ke whole before -> L3R62Inventory ne ke whole physical letters ->
  L3R62Inventory ne ke whole
    (appendTransitions physical (MoreTransitions (Fired ne ke (ORemove actor) tag checked) NoTransitions)) letters
exactRemoveInventory {name} {key} {world} {error} {value} ne ke actor
    {before = MkSystemState ambient rows} {afterState} model obs laws empty physical tag checked remaining split reached previous =
  case removeSourceView ne ke actor ambient rows tag afterState raw of
    MkRemoveSourceView fiber found guard _ => frame (trans
      (installedAtFound ne actor (MkSystemState ambient rows) fiber found)
      (inactiveLife (fiberLifecycle fiber) (middleTrue (retired fiber) (isInactive (fiberLifecycle fiber))
        (not (hasChild @{ne} {name} {key} {world} {error} {value} actor rows)) guard)))
  where
    0 raw : applyAction {name} {key} {world} {error} {value} @{ne} @{ke} (ORemove actor) (MkSystemState ambient rows) = Just (tag, afterState)
    raw = checkedActionProjects ne ke (ORemove actor) (MkSystemState ambient rows) afterState tag checked

    0 middleTrue : (outer, middle, last : Bool) -> (outer && middle && last) = True -> middle = True
    middleTrue False _ _ Refl impossible
    middleTrue True False _ Refl impossible
    middleTrue True True _ _ = Refl

    0 inactiveLife : {deps : List key} -> {provision : CoeffectSpec key} ->
      (life : Lifecycle key value world error name deps provision) -> isInactive life = True -> installed life = False
    inactiveLife (Inactive _) _ = Refl
    inactiveLife (Reloading _ _ _) Refl impossible
    inactiveLife (Active _ _) Refl impossible
    inactiveLife (Unloading _ _ _) Refl impossible

    0 frame : (0 inactive : installedAt @{ne} actor (the (SystemState name key value world error) (MkSystemState ambient rows)) = False) ->
      L3R62Inventory ne ke whole
        (appendTransitions physical (MoreTransitions (Fired ne ke (ORemove actor) tag checked) NoTransitions)) letters
    frame inactive = l3r62FrameInventory ne ke physical (ORemove actor) tag checked remaining split Refl
      (l3r56InactiveOwnProjection ne ke (ORemove actor) tag checked inactive
        (exactUninstalledRow model obs laws empty reached previous actor inactive))
      (l3r62CarryOff ne ke actor (ORemove actor) tag checked inactive
        (installedAtMissing ne actor afterState Nothing (removeTargetIsAbsent ne ke actor
          (MkSystemState ambient rows) afterState tag raw) Refl)) previous

0 exactStepInventory :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization nameEq keyEq whole stage effect) -> ExactPhysicalObservation model ->
  ExactIteratorPairwise name gamma stage effect -> (0 empty : bindings (registry first) = []) ->
  GuardLegalCut nameEq keyEq whole before ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq action tag checked) remaining) = whole) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  (nextWord : List (L3R61Forward whole) ** L3R62Inventory nameEq keyEq whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions)) nextWord)
exactStepInventory nameEq keyEq _ _ _ _ _ physical {letters} (OInsert actor parent component) tag checked remaining split previous =
  (letters ** l3r62InsertInventory nameEq keyEq actor parent component physical tag checked remaining split previous)
exactStepInventory nameEq keyEq _ _ _ _ _ physical {letters} (ORetire actor) tag checked remaining split previous =
  (letters ** l3r62RetireInventory nameEq keyEq actor physical tag checked remaining split previous)
exactStepInventory nameEq keyEq model obs laws empty reached physical {letters} (ORemove actor) tag checked remaining split previous =
  (letters ** exactRemoveInventory nameEq keyEq actor model obs laws empty physical tag checked remaining split reached previous)
exactStepInventory nameEq keyEq {before} {afterState} _ _ _ _ _ physical {letters} (LBegin actor) tag checked remaining split previous =
  case lBeginBoundary nameEq keyEq actor before afterState tag checked of
    (rule, _, _) => case rule of
      Refl => (letters ** l3r62BeginInventory nameEq keyEq actor physical checked remaining split previous)
exactStepInventory nameEq keyEq _ _ _ _ _ physical (LAdvance actor) tag checked remaining split previous =
  l3r63AdvanceInventory nameEq keyEq actor physical tag checked remaining split previous
exactStepInventory nameEq keyEq _ _ _ _ _ physical {letters} (LDivert actor) tag checked remaining split previous =
  (letters ** l3r62DivertInventory nameEq keyEq actor physical tag checked remaining split previous)
exactStepInventory nameEq keyEq _ _ _ _ _ physical {letters} (LLeave actor) tag checked remaining split previous =
  (letters ** l3r62LeaveInventory nameEq keyEq actor physical tag checked remaining split previous)
exactStepInventory nameEq keyEq {before} {afterState} _ _ _ _ _ physical (LUnload actor) tag checked remaining split previous =
  case lUnloadBoundary nameEq keyEq actor before afterState tag
      (checkedActionProjects nameEq keyEq (LUnload actor) before afterState tag checked) of
    (rule, _, _) => case rule of
      Refl => case l3r62CloseInventory nameEq keyEq actor physical checked remaining split previous of
        (_ ** retained ** (_, current)) => (retained ** current)

||| Scan the actual native tape without TraceIndependent: every step is
||| classified on the verified prefix, including Remove on the empty row
||| obtained from the surviving paper word. No alternative tape is tested.
export
0 exactOriginalInventory :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {first, last : SystemState name key value world error} -> (whole : Transitions first last) ->
  (0 empty : bindings (registry first) = []) -> AlignedTransitions name key world error value ne ke whole ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  (model : ExactPhysicalRealization ne ke whole stage effect) -> ExactPhysicalObservation model ->
  ExactIteratorPairwise name gamma stage effect ->
  (letters : List (L3R61Forward whole) ** (L3R62Inventory ne ke whole whole letters, GuardLegalCut ne ke whole last))
exactOriginalInventory {name} {key} {world} {error} {value} ne ke {first} {last} whole empty aligned model obs laws =
  walk NoTransitions aligned Refl GuardOrigin (l3r62InitialInventory ne ke whole empty)
  where
    0 rightEmpty : {from, to : SystemState name key value world error} ->
      (path : Transitions from to) -> appendTransitions path NoTransitions = path
    rightEmpty NoTransitions = Refl
    rightEmpty (MoreTransitions edge rest) = cong (MoreTransitions edge) (rightEmpty rest)

    0 walk : {cut : SystemState name key value world error} -> {suffix : Transitions cut last} ->
      (physical : Transitions first cut) -> {letters : List (L3R61Forward whole)} ->
      AlignedTransitions name key world error value ne ke suffix ->
      (0 split : appendTransitions physical suffix = whole) -> GuardLegalCut ne ke whole cut ->
      L3R62Inventory ne ke whole physical letters ->
      (retained : List (L3R61Forward whole) ** (L3R62Inventory ne ke whole whole retained, GuardLegalCut ne ke whole last))
    walk physical {letters} AlignedEnd split reached current =
      (letters ** (replace {p = \consumed => L3R62Inventory ne ke whole consumed letters}
        (trans (sym (rightEmpty physical)) split) current, reached))
    walk physical (AlignedStep {first = before} {middle = afterState} action tag checked following tail) split reached current =
      case exactStepInventory ne ke model obs laws empty reached physical action tag checked following split current of
        (_ ** advanced) => walk
          (appendTransitions physical (MoreTransitions (Fired ne ke action tag checked) NoTransitions)) tail
          (l3r58AdvanceSplit physical (Fired {before} {afterState} ne ke action tag checked) following split)
          (GuardReached reached (CheckedGuardMove
            (replace {p = OccursIn (Fired {before} {afterState} ne ke action tag checked)} split
              (l3r51OccursAfterAppend physical (MoreTransitions (Fired ne ke action tag checked) following) OccursHere))
            checked)) advanced
