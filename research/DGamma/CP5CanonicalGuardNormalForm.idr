module DGamma.CP5CanonicalGuardNormalForm

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCatalogueDecode
import DGamma.CP5CanonicalDecodeReduced
import DGamma.CP5CanonicalDecodedChronology
import DGamma.CP5CanonicalLifecycleDecode
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceCapital
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalSelectedMetadata
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5NativeReplayFromTrace
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 checkedCommonExecution : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {slots : List (GuardSlot name key world error value)} ->
  CommonCheckedWord ne ke protocol initial slots -> CertifiedActionTrace name key world error value ne ke initial
checkedCommonExecution {initial} (CommonEmptyWord _ _) = MkCertifiedActionTrace initial NoTransitions TraceComponentsTotalEnd
checkedCommonExecution (CommonNonemptyWord selected) = selectedNativeTape selected

private
0 safeWordExcludesClose : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} -> {actions : List (Action name key value world error)} ->
  (word : CanonicalWord ne ke actions trace) -> cursorWordSafe word = True -> LiteralCursors ne initial ->
  NoClosingEpisodes name key world error value ne ke trace
safeWordExcludesClose {name} {key} {world} {error} {value} {ne} {ke} word safe initialCursor actor
  (MkLocatedClosedEpisode before afterState earlier (MkClosedEpisode opened last opening inside installed closing) later decomposition) =
  absurd (fst (cursorAtOccurrence word safe initialCursor (unloadTransition closing) appears))
  where
    0 split : appendTransitions (appendTransitions earlier (MoreTransitions (beginTransition opening) inside))
      (MoreTransitions (unloadTransition closing) later) = trace
    split = trans (appendTransitionsAssociative earlier
      (MoreTransitions (beginTransition opening) inside) (MoreTransitions (unloadTransition closing) later))
      (trans (cong (\remaining => appendTransitions earlier (MoreTransitions (beginTransition opening) remaining))
        (sym (appendTransitionsAssociative inside (MoreTransitions (unloadTransition closing) NoTransitions) later))) decomposition)

    0 appears : OccursIn (unloadTransition closing) trace
    appears = replace {p = OccursIn (unloadTransition closing)} split
      (occurrenceAppendRight (appendTransitions earlier (MoreTransitions (beginTransition opening) inside))
        (MoreTransitions (unloadTransition closing) later) OccursHere)

||| A found common word already has full replay capital and closing-freedom
||| on its actual selected trace. No property of a separate witness tape is
||| used to justify these conclusions.
public export
record NativeCommonCandidate {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (protocol : RegistrationProtocol key value world error)
  (initial : SystemState name key value world error) (slots : List (GuardSlot name key world error value)) where
  constructor MkNativeCommonCandidate
  0 checkedSelection : CommonCheckedWord ne ke protocol initial slots
  0 selectedCapital : ReplayInvariantBundle name key world error value protocol ne ke (certifiedTrace (checkedCommonExecution checkedSelection))
  0 selectedClosingFree : NoClosingEpisodes name key world error value ne ke (certifiedTrace (checkedCommonExecution checkedSelection))

private
0 noCloseEmpty : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (initial : SystemState name key value world error) ->
  bindings (registry initial) = [] -> NoClosingEpisodes name key world error value ne ke (NoTransitions {state = initial})
noCloseEmpty ne ke initial empty = safeWordExcludesClose {ne} {ke} WordEnd Refl (literalCursorsEmpty ne initial empty)

||| Seal an already-proved least checked word without running the enumeration.
export
0 certifyFoundCommon : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  (slots : List (GuardSlot name key world error value)) -> commonGuardSlots ne roster = slots ->
  CommonCheckedWord ne ke protocol initial slots -> NativeCommonCandidate ne ke protocol initial slots
certifyFoundCommon ne ke protocol initial roster capital [] exact (CommonEmptyWord quietEnd healthyEnd) =
  MkNativeCommonCandidate (CommonEmptyWord quietEnd healthyEnd)
    (nativeReplayFromTrace ne ke protocol NoTransitions AlignedEnd RegistrationDisciplineEnd
      (replayInitialWellFormed (nativeRightReplay capital)) (replayInitialEmpty (nativeRightReplay capital))
      quietEnd healthyEnd TraceComponentsTotalEnd (emptyTraceIndependent ke))
    (noCloseEmpty ne ke initial (replayInitialEmpty (nativeRightReplay capital)))
certifyFoundCommon {name} {key} {world} {error} {value} ne ke protocol initial roster capital (first :: rest) exact
    (CommonNonemptyWord {empty} selected) = certify (selectedWitness (selectedFromSlots selected)) Refl
  where
    0 certify : (picked : LicensedGuardWord name key world error value protocol ne ke initial (guardRosterEdge ne (first :: rest))
      (slotLabel first rest) (selectedWord (selectedFromSlots selected))) ->
      picked = selectedWitness (selectedFromSlots selected) -> NativeCommonCandidate ne ke protocol initial (first :: rest)
    certify picked same = package (nativeGuardWord picked) (nativeWordDiscipline picked) (nativeWordCursorSafety picked)
      (trans (cong nativeGuardWord same) Refl)
      where
        0 package : (native : GuardCheckedWord name key world error value ne ke initial (guardRosterEdge ne (first :: rest))
          (slotLabel first rest) (selectedWord (selectedFromSlots selected))) ->
          RegistrationDiscipline protocol ne (certifiedTrace (wordExecution (checkedWordRun native))) ->
          cursorWordSafe (wordEvidence (checkedWordRun native)) = True ->
          native = nativeGuardWord (selectedWitness (selectedFromSlots selected)) ->
          NativeCommonCandidate ne ke protocol initial (first :: rest)
        package _ discipline safe Refl = MkNativeCommonCandidate (CommonNonemptyWord selected)
          (nativeReplayFromTrace ne ke protocol (certifiedTrace (selectedNativeTape selected))
            (wordAligned (wordEvidence (checkedWordRun (nativeGuardWord (selectedWitness (selectedFromSlots selected)))))) discipline
            (replayInitialWellFormed (nativeRightReplay capital)) empty
            (quietResult (nativeGuardWord (selectedWitness (selectedFromSlots selected))))
            (healthyResult (nativeGuardWord (selectedWitness (selectedFromSlots selected))))
            (certifiedTotality (selectedNativeTape selected))
            (selectedCommonIndependent ne ke protocol initial roster capital first rest exact selected))
          (safeWordExcludesClose (wordEvidence (checkedWordRun (nativeGuardWord (selectedWitness (selectedFromSlots selected)))))
            safe (literalCursorsEmpty ne initial empty))

||| Sealing adds replay and closing-freedom without changing the chosen
||| checked word or its indexed native execution.
export
0 certifiedCommonSelection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> (capital : NativeEpisodeInputs protocol inputs) ->
  (slots : List (GuardSlot name key world error value)) -> (exact : commonGuardSlots ne roster = slots) ->
  (found : CommonCheckedWord ne ke protocol initial slots) ->
  checkedSelection (certifyFoundCommon ne ke protocol initial roster capital slots exact found) = found
certifiedCommonSelection ne ke protocol initial roster capital [] exact (CommonEmptyWord _ _) = Refl
certifiedCommonSelection ne ke protocol initial roster capital (first :: rest) exact (CommonNonemptyWord _) = Refl

||| Joint search from the native matched inputs, including the empty support
||| and empty tape case. A success is independently licensed, ranked,
||| closing-free, quiet and native-independent, with exact root order and
||| every matched control slot in the reference namespace. Existence and preservation of the actual
||| closing-deletion endpoints are separate proof obligations.
export
0 checkNativeCommonCandidate : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  NativeEpisodeInputs protocol inputs ->
  Maybe (roster : CommonGuardRoster inputs ** NativeCommonCandidate ne ke protocol initial (commonGuardSlots ne roster))
checkNativeCommonCandidate ne ke protocol initial left right inputs capital =
  attempt (commonGuardRoster ne ke protocol left right inputs capital)
  where
    0 attempt : (roster : CommonGuardRoster inputs) -> Maybe (r : CommonGuardRoster inputs ** NativeCommonCandidate ne ke protocol initial (commonGuardSlots ne r))
    attempt roster = case checkCommonGuardRoster ne ke protocol initial roster capital of
      Nothing => Nothing
      Just found => Just (roster ** certifyFoundCommon ne ke protocol initial roster capital (commonGuardSlots ne roster) Refl found)

private
0 checkedEmptyReference : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> {trace : Transitions initial end} ->
  CanonicalWord ne ke [] trace -> quiet @{ne} @{ke} end = True -> noFailedFibers end = True ->
  CommonCheckedWord ne ke protocol initial []
checkedEmptyReference WordEnd quietEnd healthyEnd = CommonEmptyWord quietEnd healthyEnd

||| Unconditional inhabited search for the actual Lemma-72 reference
||| reduction. Its complete decoded IDs witness one fully licensed native
||| candidate. The selected candidate is the rank/ID minimum among *all*
||| checked interleavings, not the physical order of that existence witness.
||| A9 contributes only its kind/current-generation match, not its order.
export
0 normalizeReferenceReduction : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> (right : Transitions initial endR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  ClosingFreeReduction name key world error value protocol ne ke right ->
  NativeCommonCandidate ne ke protocol initial (commonGuardSlots ne roster)
normalizeReferenceReduction {name} {key} {world} {error} {value} ne ke protocol initial right inputs roster capital reduction =
  finish (commonGuardSlots ne roster) Refl (decodeReferenceReduction ne ke protocol right inputs roster capital reduction)
  where
    0 replay : ReplayInvariantBundle name key world error value protocol ne ke (reducedTrace reduction)
    replay = chainReplayCapital (reducedPremises reduction)

    0 finish : (slots : List (GuardSlot name key world error value)) -> (exact : commonGuardSlots ne roster = slots) ->
      DecodedReferenceWord ne ke slots (reducedTrace reduction) -> NativeCommonCandidate ne ke protocol initial slots
    finish [] exact (DecodedNoSlots word) = certifyFoundCommon ne ke protocol initial roster capital [] exact
      (checkedEmptyReference word (replayQuiet replay) (replayNoFailure replay))
    finish (first :: rest) exact (DecodedSlots ids permutation word preserves) =
      case catalogueForDecodedNativeWord ne ke protocol first rest ids permutation word (replayDiscipline replay)
          (replace {p = \slots => WordCatalogEntries protocol (map slotAction slots)} exact (commonGuardCatalog ne roster capital)) of
        (table ** approved) => certifyFoundCommon ne ke protocol initial roster capital (first :: rest) exact
          (selectedSlotWord ne ke protocol initial (replayInitialEmpty replay) first rest table
            (normalizeLicensedFromSource ne ke protocol (replayInitialEmpty replay) (guardRosterEdge ne (first :: rest))
              (slotPriority (first :: rest)) (slotLabel first rest) (catalogueAtID protocol first rest table)
              (numberSlots 0 (length (first :: rest))) ids permutation
              (rightDecodedGuardChronology ne ke protocol roster capital reduction first rest exact ids permutation word preserves)
              word (replayTotal replay) (replayQuiet replay) (replayNoFailure replay)
              (closingFreeCursorSafe ne ke protocol word replay (reducedClosingFree reduction)) approved))

||| Repaired native Part (1) search: compute the Lemma-72 reduction, then
||| return one common least guard-checked native tape under order-free A9.
||| Agreement with original/reduced endpoints is a separate observation
||| theorem; this construction assumes neither it nor existence of a sort.
export
0 normalizeNativeCommonCandidate : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  NativeEpisodeInputs protocol inputs ->
  (roster : CommonGuardRoster inputs ** NativeCommonCandidate ne ke protocol initial (commonGuardSlots ne roster))
normalizeNativeCommonCandidate ne ke protocol initial left right inputs capital =
  choose (commonGuardRoster ne ke protocol left right inputs capital)
  where
    0 choose : (roster : CommonGuardRoster inputs) ->
      (shared : CommonGuardRoster inputs ** NativeCommonCandidate ne ke protocol initial (commonGuardSlots ne shared))
    choose roster = (roster ** normalizeReferenceReduction ne ke protocol initial right inputs roster capital
      (deleteAllClosingEpisodesSpike ne ke protocol right (MkCanonicalizationPremises (nativeRightReplay capital))))

||| The order-free A9 entry point, exposing precisely the existing native
||| replay and raw-name premises. In particular no accepted chronology,
||| endpoint equality, or candidate-existence hypothesis is required.
export
0 nativeTheorem73Part1Search : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  ReplayInvariantBundle name key world error value protocol ne ke left ->
  ReplayInvariantBundle name key world error value protocol ne ke right ->
  UniqueRawNameInsertions name key world error value ne ke left ->
  UniqueRawNameInsertions name key world error value ne ke right ->
  GeneratedOrchestrationPaired name key world error value ne left right (generatedGenerationBijection inputs) ->
  (roster : CommonGuardRoster inputs ** NativeCommonCandidate ne ke protocol initial (commonGuardSlots ne roster))
nativeTheorem73Part1Search ne ke protocol initial left right inputs replayL replayR uniqueL uniqueR paired =
  normalizeNativeCommonCandidate ne ke protocol initial left right inputs (MkNativeEpisodeInputs replayL replayR uniqueL uniqueR paired)

||| Strict A9 also suffices, without making its extra chronology laws a
||| premise of the common deterministic search. Its original strict control
||| word comparison remains available as `strictRetainedControlChain`.
export
0 nativeTheorem73Part1SearchStrict : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  ReplayInvariantBundle name key world error value protocol ne ke left ->
  ReplayInvariantBundle name key world error value protocol ne ke right ->
  UniqueRawNameInsertions name key world error value ne ke left ->
  UniqueRawNameInsertions name key world error value ne ke right ->
  GeneratedOrchestrationMatched name key world error value ne left right (generatedGenerationBijection inputs) ->
  (roster : CommonGuardRoster inputs ** NativeCommonCandidate ne ke protocol initial (commonGuardSlots ne roster))
nativeTheorem73Part1SearchStrict ne ke protocol initial left right inputs replayL replayR uniqueL uniqueR matched =
  nativeTheorem73Part1Search ne ke protocol initial left right inputs replayL replayR uniqueL uniqueR (generatedOrchestrationForgetOrder matched)
