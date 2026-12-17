module DGamma.CP5ReachedProjectionAdvance

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ReachedProjectionPlan
import DGamma.CP5L3R48NoUnloadingSuffix
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65ReadActiveRow
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| One actual rebuilt edge, with the original tag and exact owner row
||| (including a native continuation or accumulator). No success field is
||| ever supplied at a projected origin by a caller.
public export
record RecheckedOwnerStep
  {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  (action : Action name key value world error) (tag : RuleTag)
  (originalAfter, projected : SystemState name key value world error) where
  constructor MkRecheckedOwnerStep
  projectedNext : SystemState name key value world error
  0 projectedChecked : checkedApplyAction @{ne} @{ke} action projected = Just (tag, projectedNext)
  0 projectedNextWorld : worldState projectedNext = worldState originalAfter
  0 projectedNextOwner : RuntimeLookupImage {name} {key} {world} {error} {value}
    (lookupFiber @{ne} (actionOwner action) (registry originalAfter)) (lookupFiber @{ne} (actionOwner action) (registry projectedNext))

export
0 checkReachedRaw :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (action : Action name key value world error) -> (tag : RuleTag) ->
  (source, target : SystemState name key value world error) -> registryWellFormed @{ne} @{ke} source = True ->
  applyAction @{ne} @{ke} action source = Just (tag, target) ->
  checkedApplyAction @{ne} @{ke} action source = Just (tag, target)
checkReachedRaw ne ke action tag source target valid raw = rewrite raw in
  rewrite preservationTheoremProof ne ke action source target tag valid raw in Refl

0 matchesSelf : {name, key : Type} -> {deps : List key} ->
  (ne : DecEq name) -> (view : View name deps) -> targetMatches @{ne} (Just view) view = True
matchesSelf ne EmptyView = Refl
matchesSelf ne (ProviderView provider tail) with (decEq @{ne} provider provider)
  matchesSelf ne (ProviderView provider tail) | Yes Refl = matchesSelf ne tail
  matchesSelf ne (ProviderView provider tail) | No apart = void (apart Refl)

||| A final retained episode cannot enter Unloading. The actual raw rule
||| then distinguishes the matched Iter and Finish branches.
export
0 finalEpisodeNotUnloading :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {first, final : SystemState name key value world error} -> {suffix : Transitions first final} ->
  FinalEpisodeAt ne ke actor suffix -> Not (unloadingEndpoint @{ne} actor first = True)
finalEpisodeNotUnloading {ne} {ke} {actor} {final} kept starts =
  case l3r65ReadActiveRow ne final actor (finalEpisodeActive kept) of
    MkL3R65ActiveRow component parent bit table undo view atEnd =>
      l3r48NoUnloadingSuffix ne ke actor (finalEpisodeInstalled kept)
        (MkFiber component parent bit table (Active undo view)) atEnd Refl starts

export
0 replaceOwnerStep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (action : Action name key value world error) ->
  (tag, actual : RuleTag) -> (oldL, oldR, nextL, nextR : Fiber name key value world error) -> (ambient : world) ->
  (source, afterState, projected : SystemState name key value world error) ->
  lookupFiber @{ne} (actionOwner action) (registry source) = Just oldL ->
  lookupFiber @{ne} (actionOwner action) (registry projected) = Just oldR ->
  registryWellFormed @{ne} @{ke} projected = True ->
  applyAction @{ne} @{ke} action source = Just (tag, afterState) ->
  applyAction @{ne} @{ke} action source = Just (actual, MkSystemState ambient (replaceBinding @{ne} (actionOwner action) nextL (registry source))) ->
  applyAction @{ne} @{ke} action projected = Just (actual, MkSystemState ambient (replaceBinding @{ne} (actionOwner action) nextR (registry projected))) ->
  RuntimeRowImage nextL nextR -> RecheckedOwnerStep ne ke action tag afterState projected
replaceOwnerStep {name} {key} {world} {error} {value} ne ke action tag actual oldL oldR nextL nextR ambient source afterState projected here there valid fired original rebuilt image =
  case justInjective (trans (sym fired) original) of
    Refl => MkRecheckedOwnerStep _ (checkReachedRaw ne ke action actual projected _ valid rebuilt) Refl
      (replace {p = \right => RuntimeLookupImage {name} {key} {world} {error} {value}
         (lookupFiber @{ne} (actionOwner action) (replaceBinding @{ne} (actionOwner action) nextL (registry source))) right}
        (sym (lookupReplacedFiber @{ne} (actionOwner action) oldR nextR (registry projected) there))
        (replace {p = \left => RuntimeLookupImage {name} {key} {world} {error} {value} left (Just nextR)}
          (sym (lookupReplacedFiber @{ne} (actionOwner action) oldL nextL (registry source) here)) (SamePresent image)))

0 replayNonemptyYield :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (before, afterState, projected : SystemState name key value world error) -> (tag : RuleTag) ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table, projectedTable : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  lookupFiber @{ne} actor (registry before) = Just (MkFiber component parent bit table (Reloading (step :: rest) undo view)) ->
  lookupFiber @{ne} actor (registry projected) = Just (MkFiber component parent bit projectedTable (Reloading (step :: rest) undo view)) ->
  targetMatches @{ne} (targetFiber @{ne} @{ke} (MkFiber component parent bit table (Reloading (step :: rest) undo view)) (registry before)) view = True ->
  targetMatches @{ne} (targetFiber @{ne} @{ke} (MkFiber component parent bit projectedTable (Reloading (step :: rest) undo view)) (registry projected)) view = True ->
  (capability : DepValues key value (dependencies (componentDependencies component))) ->
  resolveCommittedValues @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies component)) view (registry before) = Just capability ->
  resolveCommittedValues @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies component)) view (registry projected) = Just capability ->
  bindings (ownedValues projectedTable) = bindings (ownedValues table) ->
  worldState projected = worldState before -> registryWellFormed @{ne} @{ke} projected = True ->
  applyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, afterState) ->
  (local : LocalState key value world (componentProvisions component)) ->
  (inverse : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  runStepEffect step capability (MkLocalState (worldState before)
    (restrictOwnedPreservingOrder @{ke} (componentProvisions component) (ownedValues table))) = Right (local, inverse) ->
  RecheckedOwnerStep ne ke (LAdvance actor) tag afterState projected
replayNonemptyYield ne ke actor before afterState projected tag component parent bit table projectedTable undo view step []
    here there matchedL matchedR _ resolvedL resolvedR sameTable worldEq valid raw local inverse ran =
  replaceOwnerStep ne ke (LAdvance actor) tag LFinishTag
    (MkFiber component parent bit table (Reloading [step] undo view))
    (MkFiber component parent bit projectedTable (Reloading [step] undo view))
    (MkFiber component parent bit (localTable local) (Active (pushLocalUndo @{ke} (componentProvisions component) undo inverse) view))
    (MkFiber component parent bit (localTable local) (Active (pushLocalUndo @{ke} (componentProvisions component) undo inverse) view))
    (localWorld local) before afterState projected here there valid raw
    (rewrite here in rewrite resolvedL in rewrite ran in rewrite matchedL in Refl)
    (rewrite there in rewrite resolvedR in rewrite worldEq in
      rewrite canonicalNormalizationFromEqualBindings @{ke} (componentProvisions component) (ownedValues projectedTable) (ownedValues table) sameTable in rewrite ran in rewrite matchedR in Refl) (SameRuntimeRow Refl)
replayNonemptyYield ne ke actor before afterState projected tag component parent bit table projectedTable undo view step (next :: tail)
    here there matchedL matchedR _ resolvedL resolvedR sameTable worldEq valid raw local inverse ran =
  replaceOwnerStep ne ke (LAdvance actor) tag LIterTag
    (MkFiber component parent bit table (Reloading (step :: next :: tail) undo view))
    (MkFiber component parent bit projectedTable (Reloading (step :: next :: tail) undo view))
    (MkFiber component parent bit (localTable local) (Reloading (next :: tail) (pushLocalUndo @{ke} (componentProvisions component) undo inverse) view))
    (MkFiber component parent bit (localTable local) (Reloading (next :: tail) (pushLocalUndo @{ke} (componentProvisions component) undo inverse) view))
    (localWorld local) before afterState projected here there valid raw
    (rewrite here in rewrite resolvedL in rewrite ran in rewrite matchedL in Refl)
    (rewrite there in rewrite resolvedR in rewrite worldEq in
      rewrite canonicalNormalizationFromEqualBindings @{ke} (componentProvisions component) (ownedValues projectedTable) (ownedValues table) sameTable in rewrite ran in rewrite matchedR in Refl) (SameRuntimeRow Refl)

||| Replay the same matched Advance at an already related cut. The exact
||| callback and its exact inputs are read from the original application;
||| no cross-origin law for effects is used.
0 replayMatchedAdvance :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  (before, afterState, projected : SystemState name key value world error) -> (tag : RuleTag) ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table, projectedTable : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (program : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  lookupFiber @{ne} actor (registry before) = Just (MkFiber component parent bit table (Reloading program undo view)) ->
  lookupFiber @{ne} actor (registry projected) = Just (MkFiber component parent bit projectedTable (Reloading program undo view)) ->
  targetMatches @{ne} (targetFiber @{ne} @{ke} (MkFiber component parent bit table (Reloading program undo view)) (registry before)) view = True ->
  targetMatches @{ne} (targetFiber @{ne} @{ke} (MkFiber component parent bit projectedTable (Reloading program undo view)) (registry projected)) view = True ->
  resolveCommittedValues @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies component)) view (registry projected) =
    resolveCommittedValues @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies component)) view (registry before) ->
  bindings (ownedValues projectedTable) = bindings (ownedValues table) ->
  worldState projected = worldState before -> registryWellFormed @{ne} @{ke} projected = True ->
  applyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, afterState) ->
  Not (tag = LRaiseTag) -> RecheckedOwnerStep ne ke (LAdvance actor) tag afterState projected
replayMatchedAdvance ne ke actor before afterState projected tag component parent bit table projectedTable undo view [] here there matchedL matchedR cap sameTable worldEq valid raw _ =
  replaceOwnerStep ne ke (LAdvance actor) tag LFinishTag
    (MkFiber component parent bit table (Reloading [] undo view))
    (MkFiber component parent bit projectedTable (Reloading [] undo view))
    (MkFiber component parent bit table (Active undo view)) (MkFiber component parent bit projectedTable (Active undo view))
    (worldState before) before afterState projected here there valid raw
    (rewrite here in rewrite matchedL in Refl) (rewrite there in rewrite matchedR in rewrite worldEq in Refl) (SameRuntimeRow (sym sameTable))
replayMatchedAdvance {name} {key} {world} {error} {value} ne ke actor before afterState projected tag component parent bit table projectedTable undo view
    (step :: rest) here there matchedL matchedR cap sameTable worldEq valid raw noRaise =
  readCap (resolveCommittedValues @{ne} @{ke} {value} {world} {error} deps view (registry before)) Refl
  where
    0 deps : List key
    deps = dependencies (componentDependencies component)

    0 readResult : (valueAt : DepValues key value deps) ->
      resolveCommittedValues @{ne} @{ke} {value} {world} {error} deps view (registry before) = Just valueAt ->
      (observed : Either error (LocalState key value world (componentProvisions component),
        LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))) ->
      runStepEffect step valueAt (MkLocalState (worldState before)
        (restrictOwnedPreservingOrder @{ke} (componentProvisions component) (ownedValues table))) = observed ->
      RecheckedOwnerStep ne ke (LAdvance actor) tag afterState projected
    readResult valueAt capability (Left err) ran = void (noRaise (cong fst (justInjective (trans (sym raw)
      (the (applyAction @{ne} @{ke} (LAdvance actor) before = Just (LRaiseTag,
        MkSystemState (worldState before) (replaceBinding @{ne} actor (MkFiber component parent bit table (Unloading undo view (Just err))) (registry before))))
        (rewrite here in rewrite capability in rewrite ran in Refl))))))
    readResult valueAt capability (Right (local, inverse)) ran =
      replayNonemptyYield ne ke actor before afterState projected tag component parent bit table projectedTable undo view step rest
        here there matchedL matchedR valueAt capability (trans cap capability) sameTable worldEq valid raw local inverse ran

    0 readCap : (observed : Maybe (DepValues key value deps)) ->
      resolveCommittedValues @{ne} @{ke} {value} {world} {error} deps view (registry before) = observed ->
      RecheckedOwnerStep ne ke (LAdvance actor) tag afterState projected
    readCap Nothing missing = void (nothingIsNotJust (trans (sym (the (applyAction @{ne} @{ke} (LAdvance actor) before = Nothing)
      (rewrite here in rewrite missing in Refl))) raw))
    readCap (Just values) capability = readResult values capability (runStepEffect step values (MkLocalState (worldState before)
      (restrictOwnedPreservingOrder @{ke} (componentProvisions component) (ownedValues table)))) Refl


0 reachedMatchedLiteral :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {before, afterState, final, projected : SystemState name key value world error} -> (tag : RuleTag) ->
  (fires : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, afterState)) ->
  Not (tag = LRaiseTag) ->
  (suffix : Transitions before final) -> AlignedTransitions name key world error value ne ke suffix ->
  FinalEpisodeAt ne ke actor suffix -> FinalRowImage ne ke suffix projected ->
  registryWellFormed @{ne} @{ke} before = True -> registryWellFormed @{ne} @{ke} projected = True ->
  quiet @{ne} @{ke} final = True -> worldState projected = worldState before ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  lookupFiber @{ne} actor (registry before) = Just (MkFiber component parent bit table (Reloading rest undo view)) ->
  targetMatches @{ne} (targetFiber @{ne} @{ke} (MkFiber component parent bit table (Reloading rest undo view)) (registry before)) view = True ->
  RecheckedOwnerStep ne ke (LAdvance actor) tag afterState projected
reachedMatchedLiteral ne ke actor tag fires noRaise suffix aligned kept frame valid validProjected quietEnd worldEq
    component parent True table rest undo view found matches = void (uninhabited matches)
reachedMatchedLiteral {name} {key} {world} {error} {value} ne ke actor {before} {afterState} {projected} tag fires noRaise
    suffix aligned kept frame valid validProjected quietEnd worldEq component parent False table rest undo view found matches =
  certify (reachedCommittedProjection ne ke actor suffix aligned kept valid validProjected quietEnd frame
    (viewProviders view) (MkCommittedSnapshot (MkFiber component parent False table (Reloading rest undo view)) found view Refl Refl))
  where
    0 certify :
      ( resolveView @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies component)) (registry projected) = Just view,
        resolveCommittedValues @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies component)) view (registry projected) =
          resolveCommittedValues @{ne} @{ke} {value} {world} {error} (dependencies (componentDependencies component)) view (registry before)) ->
      RecheckedOwnerStep ne ke (LAdvance actor) tag afterState projected
    certify (target, cap) = useRow (lookupFiber @{ne} actor (registry projected)) Refl
      (replace {p = \cell => RuntimeLookupImage cell
        (lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry projected))} found (frame actor kept))
      where
        0 useRow : (seen : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry projected) = seen ->
          RuntimeLookupImage (Just (MkFiber component parent False table (Reloading rest undo view))) seen ->
          RecheckedOwnerStep ne ke (LAdvance actor) tag afterState projected
        useRow (Just (MkFiber _ _ False _ (Inactive _))) _ (SamePresent (SameRuntimeRow _)) impossible
        useRow (Just (MkFiber _ _ False _ (Active _ _))) _ (SamePresent (SameRuntimeRow _)) impossible
        useRow (Just (MkFiber _ _ False _ (Unloading _ _ _))) _ (SamePresent (SameRuntimeRow _)) impossible
        useRow (Just (MkFiber _ _ True _ _)) _ (SamePresent (SameRuntimeRow _)) impossible
        useRow _ there (SamePresent (SameRuntimeRow {r = projectedTable} rows)) =
          replayMatchedAdvance ne ke actor before afterState projected tag component parent False table projectedTable undo view rest
            found there matches (rewrite target in matchesSelf ne view) cap (sym rows) worldEq validProjected
            (checkedActionProjects ne ke (LAdvance actor) before afterState tag fires) noRaise

0 reachedMatchedRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {before, afterState, final, projected : SystemState name key value world error} -> (tag : RuleTag) ->
  (fires : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, afterState)) ->
  Not (tag = LRaiseTag) ->
  (suffix : Transitions before final) -> AlignedTransitions name key world error value ne ke suffix ->
  FinalEpisodeAt ne ke actor suffix -> FinalRowImage ne ke suffix projected ->
  registryWellFormed @{ne} @{ke} before = True -> registryWellFormed @{ne} @{ke} projected = True ->
  quiet @{ne} @{ke} final = True -> worldState projected = worldState before ->
  (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry before) = Just cell ->
  (remaining : List (StepEffect key value world error (dependencies (componentDependencies (fiberComponent cell)))
    (componentProvisions (fiberComponent cell))) **
   acc : (LocalState key value world (componentProvisions (fiberComponent cell)) -> LocalState key value world (componentProvisions (fiberComponent cell))) **
   view : View name (dependencies (componentDependencies (fiberComponent cell))) **
   (fiberLifecycle cell = Reloading remaining acc view, targetMatches @{ne} (targetFiber @{ne} @{ke} cell (registry before)) view = True)) ->
  RecheckedOwnerStep ne ke (LAdvance actor) tag afterState projected
reachedMatchedRow {name} {key} {world} {error} {value} ne ke actor {before} tag fires noRaise suffix aligned kept frame valid validProjected quietEnd worldEq
    (MkFiber component parent bit table old) found (rest ** undo ** view ** (life, matches)) =
  reachedMatchedLiteral ne ke actor tag fires noRaise suffix aligned kept frame valid validProjected quietEnd worldEq
    component parent bit table rest undo view (trans found (cong Just row))
    (replace {p = \ph => targetMatches @{ne} (targetFiber @{ne} @{ke}
      (MkFiber component parent bit table ph) (registry before)) view = True} life matches)
  where
    0 row : MkFiber component parent bit table old = the (Fiber name key value world error)
      (MkFiber component parent bit table (Reloading rest undo view))
    row = cong (MkFiber component parent bit table) life

||| Rebuild a retained L-Iter/L-Finish using only its reached source row,
||| projected providers, and the original ambient at this cut.
export
0 reachedAdvance :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) ->
  {before, afterState, final, projected : SystemState name key value world error} -> (tag : RuleTag) ->
  (fires : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, afterState)) ->
  {suffixNext : Transitions afterState final} -> FinalEpisodeAt ne ke actor suffixNext ->
  (suffix : Transitions before final) -> AlignedTransitions name key world error value ne ke suffix ->
  FinalEpisodeAt ne ke actor suffix -> FinalRowImage ne ke suffix projected ->
  registryWellFormed @{ne} @{ke} before = True -> registryWellFormed @{ne} @{ke} projected = True ->
  quiet @{ne} @{ke} final = True -> worldState projected = worldState before ->
  (RecheckedOwnerStep ne ke (LAdvance actor) tag afterState projected, Either (tag = LIterTag) (tag = LFinishTag))
reachedAdvance {name} {key} {world} {error} {value} ne ke actor {before} {afterState} {final} {projected} tag fires
    keptNext suffix aligned kept frame valid validProjected quietEnd worldEq =
  readTag tag fires (advanceStructureTheorem ne ke actor before afterState tag
    (checkedActionProjects ne ke (LAdvance actor) before afterState tag fires))
  where
    0 readTag : (t : RuleTag) -> (current : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (t, afterState)) ->
      AdvanceStructure name key world error value ne ke actor t before afterState ->
      (RecheckedOwnerStep ne ke (LAdvance actor) t afterState projected, Either (t = LIterTag) (t = LFinishTag))
    readTag LIterTag current (IterAdvance cell found shape _) =
      (reachedMatchedRow ne ke actor LIterTag current (\Refl impossible) suffix aligned kept frame valid validProjected quietEnd worldEq cell found shape, Left Refl)
    readTag LFinishTag current (FinishAdvance cell found shape _) =
      (reachedMatchedRow ne ke actor LFinishTag current (\Refl impossible) suffix aligned kept frame valid validProjected quietEnd worldEq cell found shape, Right Refl)
    readTag LDivertTag _ (DivertAdvance enters) = void (finalEpisodeNotUnloading keptNext enters)
    readTag LRaiseTag _ (RaiseAdvance enters) = void (finalEpisodeNotUnloading keptNext enters)
