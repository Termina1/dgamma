module DGamma.CP5CanonicalSelectedObstructions

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedObstruction
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalReleaseOrder
import DGamma.CP5CanonicalScopeOrder
import DGamma.CP5CanonicalSelectedMetadata
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Metatheory
import Data.List
import Data.List.Elem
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
