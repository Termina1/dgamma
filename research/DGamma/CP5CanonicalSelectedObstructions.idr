module DGamma.CP5CanonicalSelectedObstructions

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedOwn
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedObstruction
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalDecodeReduced
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrencePositions
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalReleaseOrder
import DGamma.CP5CanonicalScopeOrder
import DGamma.CP5CanonicalSelectedMetadata
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceSortPlacement
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5RetiredFlagEvaluationSpike
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5UniqueRawNameDeletion
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A failed native guard after a checked prefix is an obstruction to every
||| replay of that prefix followed by the attempted action, not merely to
||| one adjacent swap. The same literal prefix reaches the same cut.
export
0 checkedPrefixObstructs :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, cut, end : SystemState name key value world error} ->
  {prior : Transitions initial cut} -> {other : Transitions initial end} ->
  (leading : List (Action name key value world error)) -> CanonicalWord ne ke leading prior ->
  (advance : Action name key value world error) -> (tail : List (Action name key value world error)) ->
  checkedApplyAction @{ne} @{ke} advance cut = Nothing ->
  Not (CanonicalWord ne ke (leading ++ advance :: tail) other)
checkedPrefixObstructs leading actual advance tail denied alternative =
  case splitCanonicalWord leading (advance :: tail) alternative of
    (_ ** _ ** _ ** (_, samePrefix, WordStep _ _ checked _ _)) =>
      case canonicalWordSameEnd actual samePrefix of
        Refl => nothingIsNotJust (trans (sym denied) checked)

private
0 labelsAppend : {a : Type} -> (label : Nat -> a) -> (xs, ys : List Nat) ->
  map label (xs ++ ys) = map label xs ++ map label ys
labelsAppend label [] ys = Refl
labelsAppend label (x :: xs) ys = cong (label x ::) (labelsAppend label xs ys)

||| A complete candidate that puts the blocked action immediately after the
||| same prefix is rejected by the licensed verifier, irrespective of how
||| it arranges the rest. No comparison of support ranks is needed.
export
0 licensedPrefixRefused :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> (0 empty : bindings (registry initial) = []) ->
  (edge : Nat -> Nat -> Bool) -> (label : Nat -> Action name key value world error) ->
  (permits : (id : Nat) -> ActionCatalogEntries protocol (label id)) ->
  {cut : SystemState name key value world error} -> {prior : Transitions initial cut} ->
  (leading : List Nat) -> CanonicalWord ne ke (map label leading) prior ->
  (wanted : Nat) -> (tail : List Nat) -> checkedApplyAction @{ne} @{ke} (label wanted) cut = Nothing ->
  checkLicensedGuardCandidate ne ke protocol initial empty edge label permits (leading ++ wanted :: tail) = Nothing
licensedPrefixRefused ne ke protocol initial empty edge label permits leading actual wanted tail denied =
  inspect (checkLicensedGuardCandidate ne ke protocol initial empty edge label permits (leading ++ wanted :: tail)) Refl
  where
    0 inspect : (result : Maybe (LicensedGuardWord name key world error value protocol ne ke initial edge label (leading ++ wanted :: tail))) ->
      checkLicensedGuardCandidate ne ke protocol initial empty edge label permits (leading ++ wanted :: tail) = result ->
      checkLicensedGuardCandidate ne ke protocol initial empty edge label permits (leading ++ wanted :: tail) = Nothing
    inspect Nothing exact = exact
    inspect (Just candidate) _ = void (checkedPrefixObstructs (map label leading) actual (label wanted) (map label tail) denied
      (replace {p = \xs => CanonicalWord ne ke xs (certifiedTrace (wordExecution (checkedWordRun (nativeGuardWord candidate))))}
        (labelsAppend label leading (wanted :: tail)) (wordEvidence (checkedWordRun (nativeGuardWord candidate)))))

||| Two cuts in a single checked word: the proposed early cut and the
||| actual source of a particular later occurrence. The ID split chooses
||| the physical copy, even when actions repeat. All tapes below are
||| literally segments of the selected tape.
public export
record GuardOccurrenceWindow {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  {initial, end : SystemState name key value world error} (0 whole : Transitions initial end)
  (label : Nat -> Action name key value world error)
  (leading, skipped : List Nat) (wanted : Nat) (tail : List Nat) where
  constructor MkGuardOccurrenceWindow
  0 earlyCut : SystemState name key value world error
  0 lateCut : SystemState name key value world error
  0 afterOccurrence : SystemState name key value world error
  0 leadingTape : Transitions initial earlyCut
  0 skippedTape : Transitions earlyCut lateCut
  0 remainingTape : Transitions afterOccurrence end
  0 windowTag : RuleTag
  0 leadingEvidence : CanonicalWord ne ke (map label leading) leadingTape
  0 skippedEvidence : CanonicalWord ne ke (map label skipped) skippedTape
  0 windowFires : checkedApplyAction @{ne} @{ke} (label wanted) lateCut = Just (windowTag, afterOccurrence)
  0 remainingEvidence : CanonicalWord ne ke (map label tail) remainingTape
  0 windowDecomposition : appendTransitions leadingTape (appendTransitions skippedTape
    (MoreTransitions (Fired ne ke (label wanted) windowTag windowFires) remainingTape)) = whole

export
0 guardOccurrenceWindow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {whole : Transitions initial end} ->
  (label : Nat -> Action name key value world error) ->
  (leading, skipped : List Nat) -> (wanted : Nat) -> (tail : List Nat) ->
  CanonicalWord ne ke (map label (leading ++ skipped ++ wanted :: tail)) whole ->
  GuardOccurrenceWindow ne ke whole label leading skipped wanted tail
guardOccurrenceWindow {ne} {ke} {whole} label leading skipped wanted tail actual =
  case splitCanonicalWord (map label leading) (map label (skipped ++ wanted :: tail))
      (replace {p = \xs => CanonicalWord ne ke xs whole} (labelsAppend label leading (skipped ++ wanted :: tail)) actual) of
    (early ** before ** later ** (shape, firstWord, laterWord)) =>
      case splitCanonicalWord (map label skipped) (label wanted :: map label tail)
          (replace {p = \xs => CanonicalWord ne ke xs later} (labelsAppend label skipped (wanted :: tail)) laterWord) of
        (late ** between ** _ ** (segmented, secondWord, WordStep {middle} _ tag fires rest lastWord)) =>
          MkGuardOccurrenceWindow early late middle before between rest tag firstWord secondWord fires lastWord
            (trans (cong (appendTransitions before) segmented) shape)

||| Read the window on the exact accepted tape from Part (1), without
||| replaying its search or identifying two different runs.
export
0 selectedGuardWindow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {first : GuardSlot name key world error value} ->
  {rest : List (GuardSlot name key world error value)} ->
  {0 empty : bindings (registry initial) = []} ->
  {0 catalogue : WordCatalogEntries protocol (map slotAction (first :: rest))} ->
  (picked : SelectedFromGuardSlots name key world error value ne ke protocol initial first rest empty catalogue) ->
  (leading, skipped : List Nat) -> (wanted : Nat) -> (tail : List Nat) ->
  selectedWord (selectedFromSlots picked) = leading ++ skipped ++ wanted :: tail ->
  GuardOccurrenceWindow ne ke (certifiedTrace (checkedCommonExecution (CommonNonemptyWord picked)))
    (slotLabel first rest) leading skipped wanted tail
selectedGuardWindow {ne} {ke} {first} {rest} picked leading skipped wanted tail split =
  guardOccurrenceWindow (slotLabel first rest) leading skipped wanted tail
    (replace {p = \ids => CanonicalWord ne ke (map (slotLabel first rest) ids) (certifiedTrace (selectedNativeTape picked))}
      split (wordEvidence (checkedWordRun (nativeGuardWord (selectedWitness (selectedFromSlots picked))))))

||| Moving a child insertion, generated control, or lifecycle step to a cut
||| where its required name is absent forces a birth in the skipped native
||| segment and gives an exact refusal at that earlier cut (O-Insert and
||| Lemma 71, paper lines 1280–1288 and 2241–2260).
export
0 scopeWindowObstructs :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {whole : Transitions initial end} ->
  {label : Nat -> Action name key value world error} -> {leading, skipped, tail : List Nat} -> {wanted : Nat} ->
  (window : GuardOccurrenceWindow ne ke whole label leading skipped wanted tail) ->
  (owner : name) -> RequiresResident owner (label wanted) ->
  lookupFiber {key} {value} {world} {error} @{ne} owner (registry (earlyCut window)) = Nothing ->
  (FirstScopeBirth ne owner (skippedTape window), checkedApplyAction @{ne} @{ke} (label wanted) (earlyCut window) = Nothing)
scopeWindowObstructs {ne} {ke} {label} {wanted} window owner need absent =
  (scopeBirthBeforeUse ne ke owner (skippedTape window) (wordAligned (skippedEvidence window)) absent
    (label wanted) (windowTag window) need (windowFires window),
   refuse (checkedApplyAction @{ne} @{ke} (label wanted) (earlyCut window)) Refl)
  where
    0 refuse : (result : Maybe (RuleTag, SystemState name key value world error)) ->
      checkedApplyAction @{ne} @{ke} (label wanted) (earlyCut window) = result ->
      checkedApplyAction @{ne} @{ke} (label wanted) (earlyCut window) = Nothing
    refuse Nothing exact = exact
    refuse (Just (tag, next)) checked = void (absentBlocksUse ne ke owner (earlyCut window) next
      (label wanted) tag need absent checked)

||| If a key of the attempted birth is already declared, moving the birth
||| to the earlier cut is rejected, and a physical release is forced in
||| between. A retired or empty-table incumbent still blocks the birth.
||| No extra precedence orientation between disjoint lifetimes is inferred.
export
0 keyWindowObstructs :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {whole : Transitions initial end} ->
  {label : Nat -> Action name key value world error} -> {leading, skipped, tail : List Nat} -> {wanted : Nat} ->
  (window : GuardOccurrenceWindow ne ke whole label leading skipped wanted tail) ->
  (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  label wanted = OInsert actor parent component ->
  (owner : name) -> (shared : key) -> LiveDeclaration ne owner shared (earlyCut window) ->
  Elem shared (dependencies (componentProvisions component)) ->
  (FirstDeclarationRelease ne owner shared (skippedTape window), checkedApplyAction @{ne} @{ke} (label wanted) (earlyCut window) = Nothing)
keyWindowObstructs {ne} {ke} {label} {wanted} window actor parent component exact owner shared live claims =
  (declarationReleaseBeforeBirth ne ke owner shared (skippedTape window) (wordAligned (skippedEvidence window)) live
    actor parent component (windowTag window) claims
      (replace {p = \a => checkedApplyAction @{ne} @{ke} a (lateCut window) = Just (windowTag window, afterOccurrence window)} exact
        (windowFires window)),
   refuse (checkedApplyAction @{ne} @{ke} (label wanted) (earlyCut window)) Refl)
  where
    0 impossibleRelease : FirstDeclarationRelease ne owner shared (NoTransitions {state = earlyCut window}) -> Void
    impossibleRelease (DeclarationReleaseHere _ _ _) impossible
    impossibleRelease (DeclarationReleaseLater _ _ _ _ _) impossible

    0 refuse : (result : Maybe (RuleTag, SystemState name key value world error)) ->
      checkedApplyAction @{ne} @{ke} (label wanted) (earlyCut window) = result ->
      checkedApplyAction @{ne} @{ke} (label wanted) (earlyCut window) = Nothing
    refuse Nothing observed = observed
    refuse (Just (tag, next)) checked = void (impossibleRelease
      (declarationReleaseBeforeBirth ne ke owner shared NoTransitions AlignedEnd live actor parent component tag claims
        (replace {p = \a => checkedApplyAction @{ne} @{ke} a (earlyCut window) = Just (tag, next)} exact checked)))

||| Completely classify a failed *fresh insertion* moved to an earlier cut
||| on the same tape. The early well-formedness proof is inherited from the
||| checked prefix. This does not classify failures of end, catalogue, or
||| cursor checks, nor does an allowed early edge certify a whole retiming.
export
0 checkFreshWindowInsert :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {whole : Transitions initial end} ->
  {label : Nat -> Action name key value world error} -> {leading, skipped, tail : List Nat} -> {wanted : Nat} ->
  (window : GuardOccurrenceWindow ne ke whole label leading skipped wanted tail) ->
  (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  label wanted = OInsert actor parent component -> registryWellFormed @{ne} @{ke} initial = True ->
  lookupFiber {key} {value} {world} {error} @{ne} actor (registry (earlyCut window)) = Nothing ->
  Either (FreshInsertDelay ne parent (skippedTape window), checkedApplyAction @{ne} @{ke} (label wanted) (earlyCut window) = Nothing)
    (next : SystemState name key value world error ** tag : RuleTag **
      checkedApplyAction @{ne} @{ke} (label wanted) (earlyCut window) = Just (tag, next))
checkFreshWindowInsert {name} {key} {world} {error} {value} {ne} {ke} {label} {wanted} window actor parent component exact wf fresh =
  inspect (checkedApplyAction @{ne} @{ke} (label wanted) (earlyCut window)) Refl
  where
    0 inspect : (result : Maybe (RuleTag, SystemState name key value world error)) ->
      checkedApplyAction @{ne} @{ke} (label wanted) (earlyCut window) = result ->
      Either (FreshInsertDelay ne parent (skippedTape window), checkedApplyAction @{ne} @{ke} (label wanted) (earlyCut window) = Nothing)
        (next : SystemState name key value world error ** tag : RuleTag **
          checkedApplyAction @{ne} @{ke} (label wanted) (earlyCut window) = Just (tag, next))
    inspect (Just (tag, next)) checked = Right (next ** tag ** checked)
    inspect Nothing refused = Left (freshInsertDelayWitness ne ke actor parent component (skippedTape window)
      (wordAligned (skippedEvidence window)) (alignedTraceWellFormedEnd ne ke (leadingTape window) (wordAligned (leadingEvidence window)) wf)
      fresh (replace {p = \a => checkedApplyAction @{ne} @{ke} a (earlyCut window) = Nothing} exact refused)
      (windowTag window) (replace {p = \a => checkedApplyAction @{ne} @{ke} a (lateCut window) = Just (windowTag window, afterOccurrence window)}
        exact (windowFires window)), refused)

||| A later insertion of a unique raw name on the selected tape is fresh
||| at every earlier cut on that tape: a resident at the earlier cut would
||| provide a distinct physical birth in the prefix from the empty registry.
export
0 freshBeforeWindowBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {whole : Transitions initial end} ->
  {label : Nat -> Action name key value world error} -> {leading, skipped, tail : List Nat} -> {wanted : Nat} ->
  (window : GuardOccurrenceWindow ne ke whole label leading skipped wanted tail) ->
  (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  label wanted = OInsert actor parent component -> bindings (registry initial) = [] ->
  UniqueRawNameInsertions name key world error value ne ke whole ->
  lookupFiber {key} {value} {world} {error} @{ne} actor (registry (earlyCut window)) = Nothing
freshBeforeWindowBirth {name} {key} {world} {error} {value} {ne} {ke} {label} {wanted} window actor parent component exact empty unique =
  look (lookupFiber {key} {value} {world} {error} @{ne} actor (registry (earlyCut window))) Refl
  where
    0 suffixTape : Transitions (earlyCut window) end
    suffixTape = appendTransitions (skippedTape window)
      (MoreTransitions (Fired ne ke (label wanted) (windowTag window) (windowFires window)) (remainingTape window))

    0 laterBirth : LocatedActionOccurrence (OInsert actor parent component) suffixTape
    laterBirth = MkLocatedActionOccurrence (lateCut window) (afterOccurrence window) (skippedTape window)
      (Fired ne ke (label wanted) (windowTag window) (windowFires window)) (remainingTape window) exact Refl

    0 look : (observed : Maybe (Fiber name key value world error)) ->
      lookupFiber {key} {value} {world} {error} @{ne} actor (registry (earlyCut window)) = observed ->
      lookupFiber {key} {value} {world} {error} @{ne} actor (registry (earlyCut window)) = Nothing
    look Nothing absent = absent
    look (Just incumbent) found = void (uniqueBirthsAcrossCutImpossible name key world error value ne ke
      (leadingTape window) suffixTape
      (replace {p = UniqueRawNameInsertions name key world error value ne ke} (sym (windowDecomposition window)) unique)
      actor (fiberParent incumbent) parent (fiberComponent incumbent) component
      (sortStaticBirthFromEmpty ne ke (leadingTape window) (wordAligned (leadingEvidence window)) empty actor incumbent found) laterBirth)

||| Identify the precise skipped ID of a forced scope birth, not just a
||| matching birth label somewhere on the tape. Its ordinal is relative to
||| the checked skipped segment.
export
0 scopeBlockerSlot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} ->
  {early, late : SystemState name key value world error} -> {span : Transitions early late} ->
  (label : Nat -> Action name key value world error) -> (ids : List Nat) ->
  CanonicalWord ne ke (map label ids) span -> FirstScopeBirth ne owner span ->
  (id : Nat ** at : Elem id ids ** parent : Parent name ** component : Component key value world error **
    occurrence : LocatedActionOccurrence (OInsert owner parent component) span **
    (label id = OInsert owner parent component, locatedActionOrdinal occurrence = memberIndex at))
scopeBlockerSlot label [] WordEnd (ScopeBirthHere _ _ _ _ _ _) impossible
scopeBlockerSlot label [] WordEnd (ScopeBirthLater _ _ _ _) impossible
scopeBlockerSlot {ne} {ke} label (id :: ids) (WordStep {first} {middle} _ tag checked rest next)
    (ScopeBirthHere _ _ absent parent component inserted) =
  (id ** Here ** parent ** component **
    MkLocatedActionOccurrence first middle NoTransitions (Fired ne ke (label id) tag checked) rest inserted Refl ** (inserted, Refl))
scopeBlockerSlot {ne} {ke} label (id :: ids) (WordStep _ tag checked rest next) (ScopeBirthLater _ _ absent later) =
  case scopeBlockerSlot label ids next later of
    (hit ** at ** parent ** component ** MkLocatedActionOccurrence before afterState history picked future act shape ** (exact, time)) =>
      (hit ** There at ** parent ** component ** MkLocatedActionOccurrence before afterState
        (MoreTransitions (Fired ne ke (label id) tag checked) history) picked future act
        (cong (MoreTransitions (Fired ne ke (label id) tag checked)) shape) ** (exact, cong S time))

||| Read back the ID and exact native edge of the first physical deletion
||| forced by a shared key. The release certifies deletion of the incumbent
||| binding at that edge, not just retirement or emptying of its table.
export
0 releaseBlockerSlot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {shared : key} ->
  {early, late : SystemState name key value world error} -> {span : Transitions early late} ->
  (label : Nat -> Action name key value world error) -> (ids : List Nat) ->
  CanonicalWord ne ke (map label ids) span -> FirstDeclarationRelease ne owner shared span ->
  (id : Nat ** at : Elem id ids ** occurrence : LocatedActionOccurrence (label id) span **
    (DeclarationRelease ne owner shared (locatedTransition occurrence), locatedActionOrdinal occurrence = memberIndex at))
releaseBlockerSlot label [] WordEnd (DeclarationReleaseHere _ _ _) impossible
releaseBlockerSlot label [] WordEnd (DeclarationReleaseLater _ _ _ _ _) impossible
releaseBlockerSlot {ne} {ke} label (id :: ids) (WordStep {first} {middle} _ tag checked rest next)
    (DeclarationReleaseHere _ _ released) =
  (id ** Here ** MkLocatedActionOccurrence first middle NoTransitions (Fired ne ke (label id) tag checked) rest Refl Refl ** (released, Refl))
releaseBlockerSlot {ne} {ke} label (id :: ids) (WordStep _ tag checked rest next) (DeclarationReleaseLater _ _ _ _ later) =
  case releaseBlockerSlot label ids next later of
    (hit ** at ** MkLocatedActionOccurrence before afterState history picked future act shape ** (released, time)) =>
      (hit ** There at ** MkLocatedActionOccurrence before afterState
        (MoreTransitions (Fired ne ke (label id) tag checked) history) picked future act
        (cong (MoreTransitions (Fired ne ke (label id) tag checked)) shape) ** (released, cong S time))

private
0 lifecycleKeepsOwner :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (action : Action name key value world error) ->
  isLifecycleAction action = True ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (fiber : Fiber name key value world error) ->
  lookupFiber @{ne} (actionOwner action) (registry before) = Just fiber ->
  lookupFiber {key} {value} {world} {error} @{ne} (actionOwner action) (registry afterState) = Nothing ->
  applyAction @{ne} @{ke} action before = Just (tag, afterState) -> Void
lifecycleKeepsOwner {name} {key} {world} {error} {value} ne ke action lifecycle before afterState tag fiber from gone raw =
  case rawLifecycleRetiredFlags name key world error value ne ke action lifecycle before afterState tag fiber from raw of
    (next ** (remains, _)) => nothingIsNotJust (trans (sym gone) remains)

private
0 lostOwnerMustRemove :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (action : Action name key value world error) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (fiber : Fiber name key value world error) ->
  lookupFiber @{ne} (actionOwner action) (registry before) = Just fiber ->
  lookupFiber {key} {value} {world} {error} @{ne} (actionOwner action) (registry afterState) = Nothing ->
  applyAction @{ne} @{ke} action before = Just (tag, afterState) -> action = ORemove (actionOwner action)
lostOwnerMustRemove ne ke (OInsert actor parent component) before afterState tag fiber from gone raw =
  void (nothingIsNotJust (trans (sym gone) (oInsertResultLookup ne ke actor parent component before afterState tag raw)))
lostOwnerMustRemove ne ke (ORetire actor) before afterState tag fiber from gone raw =
  case oRetireResultLookup ne ke actor fiber before afterState tag from raw of
    (next ** (remains, _)) => void (nothingIsNotJust (trans (sym gone) remains))
lostOwnerMustRemove ne ke (ORemove actor) before afterState tag fiber from gone raw = Refl
lostOwnerMustRemove ne ke (LBegin actor) before afterState tag fiber from gone raw =
  void (lifecycleKeepsOwner ne ke (LBegin actor) Refl before afterState tag fiber from gone raw)
lostOwnerMustRemove ne ke (LAdvance actor) before afterState tag fiber from gone raw =
  void (lifecycleKeepsOwner ne ke (LAdvance actor) Refl before afterState tag fiber from gone raw)
lostOwnerMustRemove ne ke (LDivert actor) before afterState tag fiber from gone raw =
  void (lifecycleKeepsOwner ne ke (LDivert actor) Refl before afterState tag fiber from gone raw)
lostOwnerMustRemove ne ke (LLeave actor) before afterState tag fiber from gone raw =
  void (lifecycleKeepsOwner ne ke (LLeave actor) Refl before afterState tag fiber from gone raw)
lostOwnerMustRemove ne ke (LUnload actor) before afterState tag fiber from gone raw =
  void (lifecycleKeepsOwner ne ke (LUnload actor) Refl before afterState tag fiber from gone raw)

||| Native physical release can only be O-Remove of the incumbent. This
||| distinguishes the forced label from O-Retire, L-Unload, or an arbitrary
||| action whose program happens to stop providing the key.
export
0 releaseIsRemove :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {owner : name} -> {shared : key} ->
  {before, afterState : SystemState name key value world error} ->
  (step : Transition before afterState) -> DeclarationRelease ne owner shared step -> transitionAction step = ORemove owner
releaseIsRemove {name} {key} {world} {error} {value} {ne} {owner} {before} {afterState} (Fired checkedNe ke action tag checked) released =
  trans (lostOwnerMustRemove checkedNe ke action before afterState tag (declaringFiber (declarationBeforeRelease released))
    (trans (atOwner before) (declarationFound (declarationBeforeRelease released))) (trans (atOwner afterState) gone)
    (checkedActionProjects checkedNe ke action before afterState tag checked)) (cong ORemove (releaseOwner released))
  where
    0 atOwner : (state : SystemState name key value world error) ->
      lookupFiber {key} {value} {world} {error} @{checkedNe} (actionOwner action) (registry state) = lookupFiber @{ne} owner (registry state)
    atOwner state = trans (lookupFiberDecEqCoherent checkedNe ne (actionOwner action) (registry state))
      (cong (\actor => lookupFiber @{ne} actor (registry state)) (releaseOwner released))

    0 gone : lookupFiber {key} {value} {world} {error} @{ne} owner (registry afterState) = Nothing
    gone = trans (cong (lookupFiber @{ne} owner) (releaseDeleted released))
      (DGamma.CP4DeletionSelectedOwn.lookupDeleteSelf @{ne} owner (registry before))

||| The first forced deletion in a numbered window is an actual O-Remove
||| slot. Both the membership and the label refer to that physical copy.
export
0 releaseControlSlot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {shared : key} ->
  {early, late : SystemState name key value world error} -> {span : Transitions early late} ->
  (label : Nat -> Action name key value world error) -> (ids : List Nat) ->
  CanonicalWord ne ke (map label ids) span -> FirstDeclarationRelease ne owner shared span ->
  (id : Nat ** at : Elem id ids ** occurrence : LocatedActionOccurrence (ORemove owner) span **
    (label id = ORemove owner, locatedActionOrdinal occurrence = memberIndex at))
releaseControlSlot {owner} label ids word firstRelease = case releaseBlockerSlot label ids word firstRelease of
  (id ** at ** MkLocatedActionOccurrence before afterState history picked future act shape ** (released, time)) =>
    let 0 remove : (transitionAction picked = ORemove owner)
        remove = releaseIsRemove picked released
    in (id ** at ** MkLocatedActionOccurrence before afterState history picked future remove shape ** (trans (sym act) remove, time))

||| In any proposed chronology, two births claiming the same key force an
||| intervening O-Remove of the first owner. The orientation is local to the
||| proposal; the opposite orientation may work if it has its own release.
||| If no such ID occurs between the births, the word cannot be native,
||| even when it does not share a prefix with the selected tape.
export
0 conflictingBirthsForceRemove :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {whole : Transitions initial end} ->
  (label : Nat -> Action name key value world error) -> (leading : List Nat) ->
  (earlier : Nat) -> (between : List Nat) -> (later : Nat) -> (tail : List Nat) ->
  CanonicalWord ne ke (map label (leading ++ earlier :: between ++ later :: tail)) whole ->
  (incumbent, incoming : name) -> (beforeParent, afterParent : Parent name) ->
  (beforeComponent, afterComponent : Component key value world error) ->
  label earlier = OInsert incumbent beforeParent beforeComponent -> label later = OInsert incoming afterParent afterComponent ->
  (shared : key) -> Elem shared (dependencies (componentProvisions beforeComponent)) ->
  Elem shared (dependencies (componentProvisions afterComponent)) ->
  (id : Nat ** (Elem id between, label id = ORemove incumbent))
conflictingBirthsForceRemove {ne} {ke} {whole} label leading earlier between later tail word incumbent incoming
    beforeParent afterParent beforeComponent afterComponent birthA birthB shared claimsA claimsB =
  case splitCanonicalWord (map label leading) (label earlier :: map label (between ++ later :: tail))
      (replace {p = \xs => CanonicalWord ne ke xs whole} (labelsAppend label leading (earlier :: between ++ later :: tail)) word) of
    (before ** _ ** _ ** (_, _, WordStep {middle = inserted} _ firstTag fired rest afterBirth)) =>
      case splitCanonicalWord (map label between) (label later :: map label tail)
          (replace {p = \xs => CanonicalWord ne ke xs rest} (labelsAppend label between (later :: tail)) afterBirth) of
        (nextCut ** skipped ** _ ** (_, skippedWord, WordStep {middle = nextBorn} _ nextTag checked _ _)) =>
          case releaseControlSlot label between skippedWord (declarationReleaseBeforeBirth ne ke incumbent shared skipped
              (wordAligned skippedWord) (declarationAfterBirth ne ke incumbent shared before inserted beforeParent beforeComponent firstTag claimsA
                (replace {p = \a => checkedApplyAction @{ne} @{ke} a before = Just (firstTag, inserted)} birthA fired))
              incoming afterParent afterComponent nextTag claimsB
              (replace {p = \a => checkedApplyAction @{ne} @{ke} a nextCut = Just (nextTag, nextBorn)} birthB checked)) of
            (id ** at ** hit ** (isRemove, _)) => (id ** (at, isRemove))

private
0 scopeNameSelf : {name : Type} -> (ne : DecEq name) -> (owner : name) -> sameName ne owner owner = True
scopeNameSelf ne owner with (decEq @{ne} owner owner)
  scopeNameSelf ne owner | Yes _ = Refl
  scopeNameSelf ne owner | No distinct = void (distinct Refl)

private
0 requiredScopeEdge :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (owner : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  (action : Action name key value world error) -> RequiresResident owner action -> birthScope ne (OInsert owner parent component) action = True
requiredScopeEdge ne owner parent component (OInsert _ (ChildOf owner) _) NeedsParent = scopeNameSelf ne owner
requiredScopeEdge ne owner parent component (ORetire owner) NeedsRetireTarget = scopeNameSelf ne owner
requiredScopeEdge ne owner parent component (ORemove owner) NeedsRemoveTarget = scopeNameSelf ne owner
requiredScopeEdge ne owner parent component (LBegin owner) NeedsBeginTarget = scopeNameSelf ne owner
requiredScopeEdge ne owner parent component (LAdvance owner) NeedsAdvanceTarget = scopeNameSelf ne owner
requiredScopeEdge ne owner parent component (LDivert owner) NeedsDivertTarget = scopeNameSelf ne owner
requiredScopeEdge ne owner parent component (LLeave owner) NeedsLeaveTarget = scopeNameSelf ne owner
requiredScopeEdge ne owner parent component (LUnload owner) NeedsUnloadTarget = scopeNameSelf ne owner

private
0 orTrueRight : (left, right : Bool) -> right = True -> (left || right) = True
orTrueRight True _ _ = Refl
orTrueRight False _ Refl = Refl

||| Scope is a forced roster edge, unlike a proposed orientation of key
||| reuse. In particular a shape cannot move a root birth required by an
||| episode to a suffix after that episode, even with disjoint keys.
export
0 requiredRosterScopeEdge :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (roster : List (GuardSlot name key world error value)) ->
  (birthID, useID : Nat) -> (birth, use : GuardSlot name key world error value) ->
  slotAt roster birthID = Just birth -> slotAt roster useID = Just use ->
  (owner : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  slotAction birth = OInsert owner parent component -> RequiresResident owner (slotAction use) ->
  guardRosterEdge ne roster birthID useID = True
requiredRosterScopeEdge ne roster birthID useID birth use birthAt useAt owner parent component born needs =
  orTrueRight (lt birthID useID && inInputChain RootChain roster birthID && inInputChain RootChain roster useID)
    (localSlotEdge ne birthID useID (slotAt roster birthID) (slotAt roster useID))
    (rewrite birthAt in rewrite useAt in rewrite born in
      rewrite requiredScopeEdge ne owner parent component (slotAction use) needs in Refl)

||| A complete candidate placing a forced predecessor at or after its use
||| fails the static chronology check, even before running native guards.
export
0 chronologyDeniesBackward :
  {edge : Nat -> Nat -> Bool} -> {word : List Nat} -> {source, target : Nat} ->
  Chronology edge word -> (from : Elem source word) -> (to : Elem target word) ->
  LTE (memberIndex to) (memberIndex from) -> edge source target = False
chronologyDeniesBackward ChronologyEnd from _ _ = void (uninhabited from)
chronologyDeniesBackward {source} (ChronologyStep ready _) from Here _ = ready source from
chronologyDeniesBackward (ChronologyStep _ _) Here (There _) reversed = void (succNotLTEzero reversed)
chronologyDeniesBackward (ChronologyStep _ later) (There from) (There to) (LTESucc reversed) =
  chronologyDeniesBackward later from to reversed

private
0 mustRefuse : {a : Type} -> (result : Maybe a) -> (a -> Void) -> result = Nothing
mustRefuse Nothing _ = Refl
mustRefuse (Just admitted) reject = void (reject admitted)

||| Reject the whole proposed order if it reverses a forced roster edge
||| (e.g. a root birth used by an earlier-placed lifecycle core).
export
0 licensedBackwardEdgeRefused :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> (0 empty : bindings (registry initial) = []) ->
  (edge : Nat -> Nat -> Bool) -> (label : Nat -> Action name key value world error) ->
  (permits : (id : Nat) -> ActionCatalogEntries protocol (label id)) ->
  (ids : List Nat) -> (source, target : Nat) -> (from : Elem source ids) -> (to : Elem target ids) ->
  LTE (memberIndex to) (memberIndex from) -> edge source target = True ->
  checkLicensedGuardCandidate ne ke protocol initial empty edge label permits ids = Nothing
licensedBackwardEdgeRefused ne ke protocol initial empty edge label permits ids source target from to reversed exists =
  mustRefuse (checkLicensedGuardCandidate ne ke protocol initial empty edge label permits ids) (\accepted =>
    void (absurd (trans (sym exists) (chronologyDeniesBackward (chosenChronology (nativeGuardWord accepted)) from to reversed))))

||| Reject the whole proposed order if it puts two conflicting births in
||| this orientation without the first owner's O-Remove in between. This
||| obstruction needs no checked prefix shared with Part (1)'s result and
||| no rank/ID comparison, catalogue law, or endpoint hypothesis.
export
0 licensedUnreleasedBirthsRefused :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> (0 empty : bindings (registry initial) = []) ->
  (edge : Nat -> Nat -> Bool) -> (label : Nat -> Action name key value world error) ->
  (permits : (id : Nat) -> ActionCatalogEntries protocol (label id)) ->
  (leading : List Nat) -> (earlier : Nat) -> (between : List Nat) -> (later : Nat) -> (tail : List Nat) ->
  (incumbent, incoming : name) -> (beforeParent, afterParent : Parent name) ->
  (beforeComponent, afterComponent : Component key value world error) ->
  label earlier = OInsert incumbent beforeParent beforeComponent -> label later = OInsert incoming afterParent afterComponent ->
  (shared : key) -> Elem shared (dependencies (componentProvisions beforeComponent)) ->
  Elem shared (dependencies (componentProvisions afterComponent)) ->
  ((id : Nat) -> Elem id between -> Not (label id = ORemove incumbent)) ->
  checkLicensedGuardCandidate ne ke protocol initial empty edge label permits (leading ++ earlier :: between ++ later :: tail) = Nothing
licensedUnreleasedBirthsRefused ne ke protocol initial empty edge label permits leading earlier between later tail
    incumbent incoming beforeParent afterParent beforeComponent afterComponent birthA birthB shared claimsA claimsB noRelease =
  mustRefuse (checkLicensedGuardCandidate ne ke protocol initial empty edge label permits (leading ++ earlier :: between ++ later :: tail))
    (\accepted => case conflictingBirthsForceRemove label leading earlier between later tail
        (wordEvidence (checkedWordRun (nativeGuardWord accepted))) incumbent incoming beforeParent afterParent beforeComponent afterComponent
        birthA birthB shared claimsA claimsB of
      (id ** (inside, removed)) => noRelease id inside removed)

private
0 selectedUniqueFromDecode :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> {reference : Transitions initial end} ->
  {slots : List (GuardSlot name key world error value)} ->
  DecodedReferenceWord ne ke slots reference -> UniqueRawNameInsertions name key world error value ne ke reference ->
  (picked : CommonCheckedWord ne ke protocol initial slots) ->
  UniqueRawNameInsertions name key world error value ne ke (certifiedTrace (checkedCommonExecution picked))
selectedUniqueFromDecode {name} {key} {world} {error} {value} {initial} (DecodedNoSlots _) _ (CommonEmptyWord _ _) =
  MkUniqueRawNameInsertions (\actor, p, q, c, d, left, right => void (nothingIsNotJust
    (rawInsertionNameAtLocated name key world error value (NoTransitions {state = initial}) actor p c left)))
selectedUniqueFromDecode {ne} {ke} (DecodedSlots {first} {rest} ids sourcePermutation sourceTape _) unique (CommonNonemptyWord picked) =
  candidateUniqueFromIDs (MkNativeCandidateIDs (slotLabel first rest) ids (selectedWord (selectedFromSlots picked))
    (reordersUnique sourcePermutation (numberSlotsDistinct 0 (length (first :: rest))))
    (reordersUnique selectedPermutation (numberSlotsDistinct 0 (length (first :: rest)))) sourceTape
    (wordEvidence (checkedWordRun (nativeGuardWord (selectedWitness (selectedFromSlots picked)))))
    (\id, found => fst (reordersSameVertices selectedPermutation id) (snd (reordersSameVertices sourcePermutation id) found))
    (\id, found => fst (reordersSameVertices sourcePermutation id) (snd (reordersSameVertices selectedPermutation id) found))) unique
  where
    0 selectedPermutation : Reorders (numberSlots 0 (length (first :: rest))) (selectedWord (selectedFromSlots picked))
    selectedPermutation = occurrenceEnumerationSound (numberSlots 0 (length (first :: rest))) (enumerated (selectedFromSlots picked))

||| The raw freshness needed to classify early insertion attempts is
||| inherited by the very selection of repaired Part (1). The actual
||| Lemma-72 decoding and distinct selected IDs transport the reference
||| trace's native uniqueness; no property of a new candidate is assumed.
export
0 selectedRawFreshness :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} ->
  (right : Transitions initial endR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  (picked : NativeCommonCandidate ne ke protocol initial (commonGuardSlots ne roster)) ->
  UniqueRawNameInsertions name key world error value ne ke (certifiedTrace (checkedCommonExecution (checkedSelection picked)))
selectedRawFreshness {name} {key} {world} {error} {value} ne ke protocol right inputs roster capital picked =
  readBack (deleteAllClosingEpisodesSpike ne ke protocol right (MkCanonicalizationPremises (nativeRightReplay capital)))
  where
    0 readBack : ClosingFreeReduction name key world error value protocol ne ke right ->
      UniqueRawNameInsertions name key world error value ne ke (certifiedTrace (checkedCommonExecution (checkedSelection picked)))
    readBack reduction = selectedUniqueFromDecode (decodeReferenceReduction ne ke protocol right inputs roster capital reduction)
      (uniqueInsertionsAfterReduction name key world error value ne ke protocol reduction (nativeRightUnique capital)) (checkedSelection picked)
