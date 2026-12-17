module DGamma.CP5ReachedProjectionRows

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ReachedProjectionPlan
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Drop a non-retained installation without altering the literal component,
||| parent or explicit retire bit. Exact native recovery from an empty
||| birth later justifies the empty row when its next retained Begin fires.
public export
idleProjection : {name, key, world, error : Type} -> {value : key -> Type} -> Fiber name key value world error -> Fiber name key value world error
idleProjection (MkFiber component parent bit _ _) = MkFiber component parent bit emptyOwned (Inactive Nothing)

public export
data ProjectedRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (withdrawn : List name) -> (actor : name) -> (kept : Type) ->
  Maybe (Fiber name key value world error) -> Maybe (Fiber name key value world error) -> Type where
  NeverPresent : {name, key, world, error : Type} -> {value : key -> Type} ->
    {withdrawn : List name} -> {actor : name} -> {kept : Type} ->
    ProjectedRow {key} {world} {error} {value} withdrawn actor kept Nothing Nothing
  Withdrawn : {name, key, world, error : Type} -> {value : key -> Type} ->
    {withdrawn : List name} -> {actor : name} -> {kept : Type} ->
    {row : Fiber name key value world error} -> (0 drops : Elem actor withdrawn) -> ProjectedRow withdrawn actor kept (Just row) Nothing
  ProjectedIdle : {name, key, world, error : Type} -> {value : key -> Type} ->
    {withdrawn : List name} -> {actor : name} -> {kept : Type} ->
    {row : Fiber name key value world error} -> (0 survives : Not (Elem actor withdrawn)) -> (0 inactive : Not kept) ->
    ProjectedRow withdrawn actor kept (Just row) (Just (idleProjection row))
  ProjectedLive : {name, key, world, error : Type} -> {value : key -> Type} ->
    {withdrawn : List name} -> {actor : name} -> {kept : Type} ->
    {row : Fiber name key value world error} -> (0 survives : Not (Elem actor withdrawn)) -> (0 running : kept) ->
    {other : Fiber name key value world error} -> (0 image : RuntimeRowImage row other) ->
    ProjectedRow withdrawn actor kept (Just row) (Just other)

public export
0 CutProjection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (withdrawn : List name) ->
  {first, final : SystemState name key value world error} ->
  Transitions first final -> SystemState name key value world error -> Type
CutProjection {name} {key} {world} {error} {value} ne ke withdrawn {first} suffix replay =
  (actor : name) -> ProjectedRow withdrawn actor (FinalEpisodeAt ne ke actor suffix)
    (lookupFiber {name} {key} {value} {world} {error} @{ne} actor (registry first))
    (lookupFiber {name} {key} {value} {world} {error} @{ne} actor (registry replay))

||| Across a checked foreign action the suffix remains retained iff its
||| shorter suffix is retained. The source installed bit is a frame fact.
export
0 foreignFinalEpisode :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {before, afterState, final : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (fires : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
  (tail : Transitions afterState final) -> Not (actor = actionOwner action) ->
  (FinalEpisodeAt ne ke actor (MoreTransitions {first = before} {middle = afterState} {finalState = final} (Fired {before} {afterState} ne ke action tag fires) tail) ->
    FinalEpisodeAt ne ke actor tail,
   FinalEpisodeAt ne ke actor tail ->
    FinalEpisodeAt ne ke actor (MoreTransitions {first = before} {middle = afterState} {finalState = final} (Fired {before} {afterState} ne ke action tag fires) tail))
foreignFinalEpisode ne ke actor {before} {afterState} action tag fires tail distinct =
  (\(MkFinalEpisodeAt (InstalledStep _ _ _ _ _ later) active) => MkFinalEpisodeAt later active,
   \(MkFinalEpisodeAt later active) => MkFinalEpisodeAt (InstalledStep action tag fires tail
      (trans (foreignInstalledStable ne ke actor action distinct before afterState tag
        (checkedActionProjects ne ke action before afterState tag fires)) (installedTraceStart later)) later) active)

export
0 transportProjectedRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {old, next : Type} ->
  {before, afterState, projected, rebuilt : Maybe (Fiber name key value world error)} ->
  before = afterState -> projected = rebuilt -> (old -> next) -> (next -> old) ->
  ProjectedRow withdrawn actor old before projected -> ProjectedRow withdrawn actor next afterState rebuilt
transportProjectedRow Refl Refl forward backward NeverPresent = NeverPresent
transportProjectedRow Refl Refl forward backward (Withdrawn drops) = Withdrawn drops
transportProjectedRow Refl Refl forward backward (ProjectedIdle survives inactive) = ProjectedIdle survives (inactive . backward)
transportProjectedRow Refl Refl forward backward (ProjectedLive survives running image) = ProjectedLive survives (forward running) image

export
0 projectedFinalRowImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {withdrawn : List name} ->
  {first, final, projected : SystemState name key value world error} -> {suffix : Transitions first final} ->
  CutProjection ne ke withdrawn suffix projected ->
  ((actor : name) -> supportedActiveAt @{ne} actor final = True -> Not (Elem actor withdrawn)) ->
  FinalRowImage ne ke suffix projected
projectedFinalRowImage {name} {key} {world} {error} {value} {withdrawn} {ne} {ke} {suffix} frame outside actor kept =
  read (frame actor)
  where
    0 read : {a, b : Maybe (Fiber name key value world error)} -> ProjectedRow withdrawn actor (FinalEpisodeAt ne ke actor suffix) a b -> RuntimeLookupImage a b
    read NeverPresent = SameMissing
    read (Withdrawn drops) = void (outside actor (finalEpisodeActive kept) drops)
    read (ProjectedIdle _ notKept) = void (notKept kept)
    read (ProjectedLive _ _ image) = SamePresent image

||| A projected registry never acquires an extra row, declaration, parent
||| link or retire bit. This is the direction used for native scope guards.
export
0 projectedMetadata :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {kept : Type} ->
  {before : Maybe (Fiber name key value world error)} ->
  (row : Fiber name key value world error) -> ProjectedRow withdrawn actor kept before (Just row) ->
  (old : Fiber name key value world error **
    (before = Just old, fiberComponent row = fiberComponent old, fiberParent row = fiberParent old, retired row = retired old))
projectedMetadata _ (ProjectedLive _ _ (SameRuntimeRow {component} {parent} {bit} {l} {life} _)) =
  (MkFiber component parent bit l life ** (Refl, Refl, Refl, Refl))
projectedMetadata _ (ProjectedIdle {row = old@(MkFiber _ _ _ _ _)} _ _) = (old ** (Refl, Refl, Refl, Refl))

export
0 projectedIdleRead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {kept : Type} ->
  {afterState : Maybe (Fiber name key value world error)} ->
  (row : Fiber name key value world error) -> ProjectedRow withdrawn actor kept (Just row) afterState ->
  Not (Elem actor withdrawn) -> Not kept -> afterState = Just (idleProjection row)
projectedIdleRead row (Withdrawn drops) survives _ = void (survives drops)
projectedIdleRead row (ProjectedLive _ runs _) _ notKept = void (notKept runs)
projectedIdleRead row (ProjectedIdle _ _) _ _ = Refl

export
0 projectedPresent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {kept : Type} ->
  {afterState : Maybe (Fiber name key value world error)} ->
  (row : Fiber name key value world error) -> ProjectedRow withdrawn actor kept (Just row) afterState ->
  Not (Elem actor withdrawn) -> (new : Fiber name key value world error ** afterState = Just new)
projectedPresent row (Withdrawn drops) survives = void (survives drops)
projectedPresent row (ProjectedLive {other} _ _ _) _ = (other ** Refl)
projectedPresent row (ProjectedIdle _ _) _ = (idleProjection row ** Refl)

||| Update the cut frame by the single actor slot. All other slots are
||| transported by actual Table-1 frame equations on the appropriate tape.
export
0 advanceCutProjection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} ->
  {before, afterState, final, projected, next : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (fires : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
  (suffix : Transitions afterState final) ->
  CutProjection ne ke withdrawn (MoreTransitions {first = before} {middle = afterState} {finalState = final} (Fired {before} {afterState} ne ke action tag fires) suffix) projected ->
  ((n : name) -> Not (n = actionOwner action) -> lookupFiber @{ne} {name} {key} {world} {error} {value} n (registry projected) = lookupFiber @{ne} {name} {key} {world} {error} {value} n (registry next)) ->
  ProjectedRow withdrawn (actionOwner action) (FinalEpisodeAt ne ke (actionOwner action) suffix)
    (lookupFiber @{ne} {name} {key} {world} {error} {value} (actionOwner action) (registry afterState)) (lookupFiber @{ne} {name} {key} {world} {error} {value} (actionOwner action) (registry next)) ->
  CutProjection ne ke withdrawn suffix next
advanceCutProjection {name} {key} {world} {error} {value} ne ke {withdrawn} {before} {afterState} {final} {projected} {next}
    action tag fires suffix earlier replayForeign own actor =
  case decEq @{ne} actor (actionOwner action) of
    Yes Refl => own
    No foreignActor => carry actor foreignActor (foreignFinalEpisode ne ke actor action tag fires suffix foreignActor)
  where
    0 carry : (actor : name) -> Not (actor = actionOwner action) ->
      (FinalEpisodeAt ne ke actor (MoreTransitions {first = before} {middle = afterState} {finalState = final}
        (Fired {before} {afterState} ne ke action tag fires) suffix) -> FinalEpisodeAt ne ke actor suffix,
       FinalEpisodeAt ne ke actor suffix -> FinalEpisodeAt ne ke actor (MoreTransitions {first = before} {middle = afterState}
        {finalState = final} (Fired {before} {afterState} ne ke action tag fires) suffix)) ->
      ProjectedRow withdrawn actor (FinalEpisodeAt ne ke actor suffix) (lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry afterState))
        (lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry next))
    carry actor distinct (forward, backward) = transportProjectedRow
      (sym (systemLocalUpdateForeign ne actor (actionOwner action) distinct before afterState
        (applyActionLocalUpdate ne ke action before afterState tag (checkedActionProjects ne ke action before afterState tag fires))))
      (replayForeign actor distinct) forward backward (earlier actor)

export
0 projectedByLookups :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {kept : Type} ->
  {a, b, aNext, bNext : Maybe (Fiber name key value world error)} ->
  a = aNext -> b = bNext -> ProjectedRow withdrawn actor kept a b -> ProjectedRow withdrawn actor kept aNext bNext
projectedByLookups Refl Refl row = row

export
0 idleProjectionCong :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (old, next : Fiber name key value world error) ->
  fiberComponent old = fiberComponent next -> fiberParent old = fiberParent next -> retired old = retired next ->
  idleProjection old = idleProjection next
idleProjectionCong (MkFiber _ _ _ _ _) (MkFiber _ _ _ _ _) Refl Refl Refl = Refl

export
0 liveProjectedOwner :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {kept : Type} ->
  {left, right : Maybe (Fiber name key value world error)} ->
  Not (Elem actor withdrawn) -> kept -> RuntimeLookupImage left right -> ProjectedRow withdrawn actor kept left right
liveProjectedOwner _ _ SameMissing = NeverPresent
liveProjectedOwner survives running (SamePresent image) = ProjectedLive survives running image

export
0 omittedLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {kept : Type} -> {old, next : Maybe (Fiber name key value world error)} ->
  Elem actor withdrawn -> ProjectedRow withdrawn actor kept old next -> next = Nothing
omittedLookup dropped NeverPresent = Refl
omittedLookup dropped (Withdrawn _) = Refl
omittedLookup dropped (ProjectedIdle keeps _) = void (keeps dropped)
omittedLookup dropped (ProjectedLive keeps _ _) = void (keeps dropped)

export
0 omittedAtNewLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {kept : Type} ->
  (old : Maybe (Fiber name key value world error)) -> Elem actor withdrawn -> ProjectedRow withdrawn actor kept old (the (Maybe (Fiber name key value world error)) Nothing)
omittedAtNewLookup Nothing _ = NeverPresent
omittedAtNewLookup (Just _) drops = Withdrawn drops
