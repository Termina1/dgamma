module DGamma.CP5ReachedSelectedSupport

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalAdvanceOrigin
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ExactSelectedPrograms
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R47InstalledDeclares
import DGamma.CP5L3R47ReachedProviderOfDeclared
import DGamma.CP5L3R47SelectedInstalled

import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48ReadOriginalUndo
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem

import Decidable.Equality

%default total
%unbound_implicits off

||| Expose the checked physical cut at an actual slot; neither prefix nor
||| edge is replayed. Lemma 71 (paper lines 2235–2260).
export
0 reachedLocatedEdge :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final, before, afterState : SystemState name key value world error} ->
  (trace : Transitions initial final) -> (hop : Transition before afterState) ->
  OccursIn hop trace -> LocatedActionOccurrence (transitionAction hop) trace
reachedLocatedEdge NoTransitions hop absent = void (noOccurrenceInEmpty absent)
reachedLocatedEdge (MoreTransitions {first} {middle} hop tail) hop OccursHere =
  MkLocatedActionOccurrence first middle NoTransitions hop tail Refl Refl
reachedLocatedEdge (MoreTransitions first tail) hop (OccursLater later) =
  case reachedLocatedEdge tail hop later of
    MkLocatedActionOccurrence start finish prior actual suffix action split =>
      MkLocatedActionOccurrence start finish (MoreTransitions first prior) actual suffix action
        (cong (MoreTransitions first) split)

||| The selected row at an arbitrary physical prefix and the seed's final
||| row inherit the same literal metadata from their checked birth IDs.
export
0 reachedSelectedMetadata :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, endL, endR, cut : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  NativeCandidateIDs ne ke left right -> UniqueRawNameInsertions name key world error value ne ke left ->
  bindings (registry initial) = [] ->
  (prior : Transitions initial cut) -> (tail : Transitions cut endR) -> appendTransitions prior tail = right ->
  (actor : name) -> (seedCell, selectedCell : Fiber name key value world error) ->
  lookupFiber @{ne} actor (registry endL) = Just seedCell ->
  lookupFiber @{ne} actor (registry cut) = Just selectedCell ->
  (fiberParent seedCell, fiberComponent seedCell) = (fiberParent selectedCell, fiberComponent selectedCell)
reachedSelectedMetadata {name} {key} {world} {error} {value} {ne} {ke} {left} {right}
    ids unique empty prior tail split actor seedCell selectedCell foundL foundR =
  case candidateIDPeerBack ids (rawMetadataBirthAtPrefix name key world error value ne ke right
      prior tail split (fst (alignedAppendSplit prior tail
        (replace {p = AlignedTransitions name key world error value ne ke} (sym split) (wordAligned (physicalWordR ids)))))
      empty actor selectedCell foundR) of
    (peer ** _ ** _) => uniqueRawBirthMetadata name key world error value ne ke left unique actor
      (fiberParent seedCell) (fiberParent selectedCell) (fiberComponent seedCell) (fiberComponent selectedCell)
      (rawMetadataBirthAtPrefix name key world error value ne ke left left NoTransitions
        (currentBirthTraceAppendEmpty name key world error value left) (wordAligned (physicalWordL ids))
        empty actor seedCell foundL) peer

||| Every reached Active row has an actual Advance, even when its literal
||| component has no callbacks (the checked empty Finish).
export
0 reachedActiveAdvance :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} ->
  (trace : Transitions initial final) -> AlignedTransitions name key world error value ne ke trace ->
  bindings (registry initial) = [] -> (actor : name) ->
  L3R65ActiveRow ne final actor -> LocatedActionOccurrence (LAdvance actor) trace
reachedActiveAdvance {name} {key} {world} {error} {value} {ne} {ke} trace aligned empty actor
    (MkL3R65ActiveRow component parent bit table undo view found) = read (componentProgram component) Refl
  where
    0 body : L3R48OriginalUndo ne ke actor trace component parent bit table undo view
    body = l3r48ReadOriginalUndo ne ke actor trace aligned empty component parent bit table undo view found

    0 at : {program : List (StepEffect key value world error (dependencies (componentDependencies component))
          (componentProvisions component))} ->
      NativeAdvanceOrigin ne ke actor trace component program -> LocatedActionOccurrence (LAdvance actor) trace
    at (MkNativeAdvanceOrigin before afterState tag _ checked occurs _ _ _ _ _ _) =
      reachedLocatedEdge trace (Fired ne ke (LAdvance actor) tag checked) occurs

    0 read : (program : List (StepEffect key value world error (dependencies (componentDependencies component))
          (componentProvisions component))) -> componentProgram component = program -> LocatedActionOccurrence (LAdvance actor) trace
    read [] exact = at (originalEmptyAdvanceOrigin body exact)
    read (step :: rest) exact = at (originalYieldAtSuffix body
      (replace {p = \program => ReachableSuffix program (step :: rest)} (sym exact) SuffixHere))

||| Structural facts of the two checked words, not comparison premises.
||| The licensed verifier supplies the right-hand fields.
public export
record ReachedSelectionFrame {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} (protocol : RegistrationProtocol key value world error)
  {initial, endL, endR : SystemState name key value world error}
  {left : Transitions initial endL} {right : Transitions initial endR}
  (ids : NativeCandidateIDs ne ke left right) where
  constructor MkReachedSelectionFrame
  0 selectionEmpty : bindings (registry initial) = []
  0 selectionValid : registryWellFormed @{ne} @{ke} initial = True
  0 seedFresh : UniqueRawNameInsertions name key world error value ne ke left
  0 seedSafe : cursorWordSafe (physicalWordL ids) = True
  0 candidateSafe : cursorWordSafe (physicalWordR ids) = True
  0 seedSettled : quiet @{ne} @{ke} endL = True
  0 candidateSettled : quiet @{ne} @{ke} endR = True
  0 seedNoFailed : noFailedFibers endL = True
  0 candidateNoFailed : noFailedFibers endR = True
  0 seedTotal : TraceComponentsTotal ne ke left
  0 candidateTotal : TraceComponentsTotal ne ke right
  0 seedDisciplined : RegistrationDiscipline protocol ne left
  0 candidateDisciplined : RegistrationDiscipline protocol ne right

||| The complete Active support transfers from a closing-free seed to the
||| selected word by the common Advance and current birth IDs.
export
0 reachedSelectionActiveForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {ids : NativeCandidateIDs ne ke left right} -> ReachedSelectionFrame protocol ids ->
  (actor : name) -> (seed : L3R65ActiveRow ne endL actor) ->
  (chosen : L3R65ActiveRow ne endR actor **
    (activeParent seed, activeComponent seed) = (activeParent chosen, activeComponent chosen))
reachedSelectionActiveForward {name} {key} {world} {error} {value} {ids} frame actor
    (MkL3R65ActiveRow c p b t u v found) =
  case candidateIDPeer ids (reachedActiveAdvance left (wordAligned (physicalWordL ids)) (selectionEmpty frame) actor
      (MkL3R65ActiveRow c p b t u v found)) of
    (peer ** _ ** _) => match (selectedAdvanceActive actor (physicalWordR ids) (candidateSafe frame) (candidateSettled frame) peer)
  where
    0 match : (row : L3R65ActiveRow ne endR actor) ->
      (chosen : L3R65ActiveRow ne endR actor ** (p,c) = (activeParent chosen, activeComponent chosen))
    match row@(MkL3R65ActiveRow d q s other old w seen) =
      (row ** reachedSelectedMetadata ids (seedFresh frame) (selectionEmpty frame) right NoTransitions
        (currentBirthTraceAppendEmpty name key world error value right) actor
        (MkFiber c p b t (Active u v)) (MkFiber d q s other (Active old w)) found seen)

export
0 reverseSelectionFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {ids : NativeCandidateIDs ne ke left right} ->
  ReachedSelectionFrame protocol ids -> ReachedSelectionFrame protocol (reverseCandidateIDs ids)
reverseSelectionFrame {ids = MkNativeCandidateIDs label ls rs uniqL uniqR wordL wordR forward backward}
    (MkReachedSelectionFrame empty valid fresh safeL safeR quietL quietR healthyL healthyR totalL totalR discL discR) =
  MkReachedSelectionFrame empty valid (candidateUniqueFromIDs (MkNativeCandidateIDs label ls rs uniqL uniqR wordL wordR forward backward) fresh)
    safeR safeL quietR quietL healthyR healthyL totalR totalL discR discL

||| A source provider's key is declared, and the same Active component
||| provisions every declared key on the other checked word.
export
0 reachedSelectionProviderForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {ids : NativeCandidateIDs ne ke left right} -> ReachedSelectionFrame protocol ids ->
  (wanted : key) -> (actor : name) ->
  providerOf @{ne} @{ke} {value} {world} {error} wanted (registry endL) = Just actor ->
  providerOf @{ne} @{ke} {value} {world} {error} wanted (registry endR) = Just actor
reachedSelectionProviderForward {name} {key} {world} {error} {value} {ne} {ke} {initial} {endL} {endR} {right} {ids}
    frame wanted actor selected = see (providerOfFiber sound) (providerOfLookup sound) (providerOfActive sound) Refl
  where
    0 sound : ProviderOfSound name key world error value ne ke wanted actor (registry endL)
    sound = providerOfSound ne ke wanted actor (registry endL) selected

    0 see : (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry endL) = Just cell ->
      isActive (fiberLifecycle cell) = True -> providerOfFiber sound = cell ->
      providerOf @{ne} @{ke} {value} {world} {error} wanted (registry endR) = Just actor
    see (MkFiber c p b t (Active u v)) found _ exact =
      case reachedSelectionActiveForward frame actor (MkL3R65ActiveRow c p b t u v found) of
        (MkL3R65ActiveRow d q s other old w seen ** metadata) =>
          l3r47ReachedProviderOfDeclared ne ke
            (MkReachedFromEmpty initial right (wordAligned (physicalWordR ids)) (selectionEmpty frame) (selectionValid frame))
            (candidateTotal frame) actor (MkFiber d q s other (Active old w)) seen Refl wanted
            (replace {p = \component => Elem wanted (dependencies (componentProvisions component))} (cong snd metadata)
              (l3r47InstalledDeclares ke wanted (MkFiber c p b t (Active u v))
                (replace {p = \fiber => memberKey @{ke} wanted (ownedValues (fiberTable fiber)) = True}
                  exact (l3r47SelectedInstalled sound))))
    see (MkFiber _ _ _ _ (Inactive _)) _ Refl _ impossible
    see (MkFiber _ _ _ _ (Reloading _ _ _)) _ Refl _ impossible
    see (MkFiber _ _ _ _ (Unloading _ _ _)) _ Refl _ impossible

||| The cursor safety certificate excludes each actual unload, including a
||| closing edge not owned by the actor whose committed view is tracked.
export
0 reachedWordNoUnload :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {actions : List (Action name key value world error)} ->
  (actor : name) -> (word : CanonicalWord ne ke actions tape) -> cursorWordSafe word = True -> NoParentUnload actor tape
reachedWordNoUnload actor WordEnd _ = NoParentUnloadEnd
reachedWordNoUnload {name} {key} {world} {error} {value} {ne} {ke} actor (WordStep action tag checked rest next) safe =
  NoParentUnloadStep (Fired ne ke action tag checked) rest
    (\unload => absurd (trans (sym (cong (\a => cursorSafeLabel a tag) unload))
      (boolAndLeft (cursorSafeLabel action tag) (cursorWordSafe next) safe)))
    (reachedWordNoUnload actor next (boolAndRight (cursorSafeLabel action tag) (cursorWordSafe next) safe))
