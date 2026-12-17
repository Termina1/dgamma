module DGamma.CP5ExactProjectedRows

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ExactFinalMask
import DGamma.CP5GuardLegalIndependent
import DGamma.CP5L3R48CheckedForeignLookup
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Native cursor image after forgetting the accumulator *function*.
||| The continuation and committed view remain literal. Ordered tables
||| are compared separately by exactMaskedRows, so this relation can be
||| extended at a retained head before proving its paper effect readback.
public export
data ExactProjectedCursor : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  Fiber name key value world error -> Fiber name key value world error -> Type where
  ExactProjectedReloading : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 comp : Component key value world error} -> {0 parent : Parent name} -> {0 retired : Bool} ->
    {0 l, r : OwnedTable key value (componentProvisions comp)} ->
    {0 program : List (StepEffect key value world error (dependencies (componentDependencies comp)) (componentProvisions comp))} ->
    {0 lu, ru : LocalState key value world (componentProvisions comp) -> LocalState key value world (componentProvisions comp)} ->
    {0 view : View name (dependencies (componentDependencies comp))} ->
    ExactProjectedCursor (MkFiber comp parent retired l (Reloading program lu view))
      (MkFiber comp parent retired r (Reloading program ru view))
  ExactProjectedActive : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 comp : Component key value world error} -> {0 parent : Parent name} -> {0 retired : Bool} ->
    {0 l, r : OwnedTable key value (componentProvisions comp)} ->
    {0 lu, ru : LocalState key value world (componentProvisions comp) -> LocalState key value world (componentProvisions comp)} ->
    {0 view : View name (dependencies (componentDependencies comp))} ->
    ExactProjectedCursor (MkFiber comp parent retired l (Active lu view)) (MkFiber comp parent retired r (Active ru view))

||| A projection deletes only selected births, keeps current metadata of
||| every other birth, and preserves installed cursors just for final
||| episodes. An actor outside its final episode has an empty dormant row.
public export
data ExactProjectedRow : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  List name -> name -> Bool -> Maybe (Fiber name key value world error) -> Maybe (Fiber name key value world error) -> Type where
  ExactBothMissing : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 erased : List name} -> {0 actor : name} -> {0 keep : Bool} -> ExactProjectedRow {key} {world} {error} {value} erased actor keep Nothing Nothing
  ExactBirthOmitted : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 erased : List name} -> {0 actor : name} -> {0 keep : Bool} -> {0 cell : Fiber name key value world error} ->
    (0 omitted : Elem actor erased) -> ExactProjectedRow erased actor keep (Just cell) Nothing
  ExactIdleRow : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 erased : List name} -> {0 actor : name} -> {0 comp : Component key value world error} ->
    {0 parent : Parent name} -> {0 retired : Bool} -> {0 table : OwnedTable key value (componentProvisions comp)} ->
    {0 life : Lifecycle key value world error name (dependencies (componentDependencies comp)) (componentProvisions comp)} ->
    (0 retained : Not (Elem actor erased)) -> ExactProjectedRow erased actor False
      (Just (MkFiber comp parent retired table life)) (Just (MkFiber comp parent retired emptyOwned (Inactive Nothing)))
  ExactLiveRow : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 erased : List name} -> {0 actor : name} -> {0 source, target : Fiber name key value world error} ->
    (0 retained : Not (Elem actor erased)) -> ExactProjectedCursor source target ->
    ExactProjectedRow erased actor True (Just source) (Just target)

public export
0 ExactCutProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> List name -> {before, final : SystemState name key value world error} ->
  Transitions before final -> SystemState name key value world error -> Type
ExactCutProjection {name} ne erased {before} suffix projected = (actor : name) ->
  ExactProjectedRow erased actor (exactFinalMask ne suffix actor)
    (lookupFiber @{ne} actor (registry before)) (lookupFiber @{ne} actor (registry projected))

export
0 exactProjectedMetadata : {name, key, world, error : Type} -> {value : key -> Type} ->
  {erased : List name} -> {actor : name} -> {keep : Bool} -> {source : Maybe (Fiber name key value world error)} ->
  (row : Fiber name key value world error) -> ExactProjectedRow erased actor keep source (Just row) ->
  (old : Fiber name key value world error **
    (source = Just old, fiberComponent row = fiberComponent old, fiberParent row = fiberParent old, retired row = retired old))
exactProjectedMetadata row frame = case frame of
  ExactIdleRow _ => (_ ** (Refl, Refl, Refl, Refl))
  ExactLiveRow _ cursor => case cursor of
    ExactProjectedReloading => (_ ** (Refl, Refl, Refl, Refl))
    ExactProjectedActive => (_ ** (Refl, Refl, Refl, Refl))

export
0 exactProjectedPresent : {name, key, world, error : Type} -> {value : key -> Type} ->
  {erased : List name} -> {actor : name} -> {keep : Bool} -> {target : Maybe (Fiber name key value world error)} ->
  (row : Fiber name key value world error) -> ExactProjectedRow erased actor keep (Just row) target ->
  Not (Elem actor erased) -> (projected : Fiber name key value world error ** target = Just projected)
exactProjectedPresent {target = Just projected} _ _ _ = (projected ** Refl)
exactProjectedPresent {target = Nothing} _ (ExactBirthOmitted omitted) outside = void (outside omitted)

||| Transport the cursor shape at a foreign native edge. This requires
||| two *actually checked* edges (or no projected edit) and the mask law;
||| it is not a hypothetical commutation or native callback replay.
export
0 exactForeignProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {erased : List name} -> (actor : name) ->
  {before, afterState, projected, next : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) -> Not (actor = actionOwner action) ->
  checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState) ->
  {keep, keepNext : Bool} -> keep = keepNext ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry next) = lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry projected) ->
  ExactProjectedRow {name} {key} {world} {error} {value} erased actor keep (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry before)) (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry projected)) ->
  ExactProjectedRow {name} {key} {world} {error} {value} erased actor keepNext (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry afterState)) (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry next))
exactForeignProjection ne ke actor {before} {afterState} action tag apart checked Refl projectedLookup beforeFrame =
  rewrite l3r48CheckedForeignLookup ne ke actor before afterState action tag checked apart in
  rewrite projectedLookup in beforeFrame

export
0 exactProjectionByLookups : {name, key, world, error : Type} -> {value : key -> Type} ->
  {erased : List name} -> {actor : name} -> {keep : Bool} ->
  {left, right, actualL, actualR : Maybe (Fiber name key value world error)} ->
  left = actualL -> right = actualR -> ExactProjectedRow erased actor keep left right -> ExactProjectedRow erased actor keep actualL actualR
exactProjectionByLookups Refl Refl relation = relation

export
0 exactOmittedAtLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  {erased : List name} -> {actor : name} -> {keep : Bool} -> (old : Maybe (Fiber name key value world error)) ->
  Elem actor erased -> ExactProjectedRow erased actor keep old Nothing
exactOmittedAtLookup Nothing _ = ExactBothMissing
exactOmittedAtLookup (Just _) omitted = ExactBirthOmitted omitted

export
0 exactOmittedLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  {erased : List name} -> {actor : name} -> {keep : Bool} -> {old, next : Maybe (Fiber name key value world error)} ->
  Elem actor erased -> ExactProjectedRow erased actor keep old next -> next = Nothing
exactOmittedLookup {next = Nothing} _ _ = Refl
exactOmittedLookup {next = Just next} omitted relation = case relation of
  ExactIdleRow retained => void (retained omitted)
  ExactLiveRow retained _ => void (retained omitted)

||| Only the acting row needs separate attention on any source step. For
||| other owners, project the exact checked lookup and installed-bit frame.
export
0 exactAdvanceCutProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} ->
  {before, afterState, final, projected, next : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 fires : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
  (tail : Transitions afterState final) ->
  ExactCutProjection ne withdrawn (MoreTransitions (Fired {before} {afterState} ne ke action tag fires) tail) projected ->
  ((actor : name) -> Not (actor = actionOwner action) -> lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry next) = lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry projected)) ->
  ExactProjectedRow {name} {key} {world} {error} {value} withdrawn (actionOwner action) (exactFinalMask ne tail (actionOwner action))
    (lookupFiber {name} {key} {world} {error} {value} @{ne} (actionOwner action) (registry afterState)) (lookupFiber {name} {key} {world} {error} {value} @{ne} (actionOwner action) (registry next)) ->
  ExactCutProjection ne withdrawn tail next
exactAdvanceCutProjection ne ke {before} {afterState} action tag fires tail earlier projectedFrame own actor =
  case decEq @{ne} actor (actionOwner action) of
    Yes Refl => own
    No foreign => exactForeignProjection ne ke actor action tag foreign fires
      (exactMaskForeignSuffix ne (Fired {before} {afterState} ne ke action tag fires) tail actor
        (foreignInstalledStable ne ke actor action foreign before afterState tag (checkedActionProjects ne ke action before afterState tag fires)))
      (projectedFrame actor foreign) (earlier actor)

public export
exactIdleCell : {name, key, world, error : Type} -> {value : key -> Type} ->
  Fiber name key value world error -> Fiber name key value world error
exactIdleCell (MkFiber component parent bit _ _) = MkFiber component parent bit emptyOwned (Inactive Nothing)

export
0 exactIdleLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {seen : Maybe (Fiber name key value world error)} ->
  (old : Fiber name key value world error) -> ExactProjectedRow withdrawn actor False (Just old) seen ->
  Not (Elem actor withdrawn) -> seen = Just (exactIdleCell old)
exactIdleLookup old relation outside = case relation of
  ExactBirthOmitted omitted => void (outside omitted)
  ExactIdleRow _ => Refl

0 exactCursorRetire : {name, key, world, error : Type} -> {value : key -> Type} ->
  {old, next : Fiber name key value world error} -> ExactProjectedCursor old next -> ExactProjectedCursor (retireFiber old) (retireFiber next)
exactCursorRetire ExactProjectedReloading = ExactProjectedReloading
exactCursorRetire ExactProjectedActive = ExactProjectedActive

export
0 exactRowRetire : {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {kept : Bool} ->
  (old, next : Fiber name key value world error) -> ExactProjectedRow withdrawn actor kept (Just old) (Just next) ->
  ExactProjectedRow withdrawn actor kept (Just (retireFiber old)) (Just (retireFiber next))
exactRowRetire old next relation = case relation of
  ExactIdleRow outside => ExactIdleRow outside
  ExactLiveRow outside cursor => ExactLiveRow outside (exactCursorRetire cursor)

export
0 exactLiveLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {seen : Maybe (Fiber name key value world error)} ->
  (old : Fiber name key value world error) -> ExactProjectedRow withdrawn actor True (Just old) seen ->
  Not (Elem actor withdrawn) -> (new : Fiber name key value world error ** (seen = Just new, ExactProjectedCursor old new))
exactLiveLookup {seen = Nothing} old (ExactBirthOmitted omitted) outside = void (outside omitted)
exactLiveLookup {seen = Just new} old relation outside = case relation of
  ExactLiveRow _ cursor => (new ** (Refl, cursor))
