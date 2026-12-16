module DGamma.CP5CanonicalGuardNormalForm

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceCapital
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalSelectedMetadata
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5NativeReplayFromTrace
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
