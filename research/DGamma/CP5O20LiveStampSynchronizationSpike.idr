module DGamma.CP5O20LiveStampSynchronizationSpike

import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionInactiveInvariant
import DGamma.CP4DeletionGenerationUnique
import DGamma.CP5O20OccurrenceStampedHistorySpike
import DGamma.CP5O20StampedHistoryFoldSpike
import DGamma.CP5O20AllNameSynchronizationSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Stronger than agreement of stamp names: the actual LIVE right lookup
||| contains the precise forward image of the live left generation, or both
||| lookups are absent. Physical ordinals may differ.
public export
0 LiveStampsMatch : {name : Type} -> (nameEq : DecEq name) ->
  RegistrationGenerationBijection name -> NameBijection name ->
  GenerationEnvironment name -> GenerationEnvironment name -> Type
LiveStampsMatch {name} nameEq mapping renaming left right =
  (selected : name) -> lookupCurrentGeneration @{nameEq} (renameForward renaming selected) right =
    map (generationForward mapping) (lookupCurrentGeneration @{nameEq} selected left)

0 otherNameImage : {name : Type} -> (renaming : NameBijection name) -> {left, right : name} ->
  Not (left = right) -> Not (renameForward renaming left = renameForward renaming right)
otherNameImage renaming {left} {right} different same =
  different (trans (sym (renameLeftInverse renaming left))
    (trans (cong (renameBackward renaming) same) (renameLeftInverse renaming right)))

0 putLiveStampsMatch : {name : Type} -> (nameEq : DecEq name) ->
  (mapping : RegistrationGenerationBijection name) -> (renaming : NameBijection name) ->
  (actor : name) -> (leftStamp, rightStamp : RegistrationGeneration name) ->
  (left, right : GenerationEnvironment name) ->
  generationForward mapping leftStamp = rightStamp ->
  LiveStampsMatch nameEq mapping renaming left right ->
  LiveStampsMatch nameEq mapping renaming
    (putCurrentGeneration @{nameEq} actor leftStamp left)
    (putCurrentGeneration @{nameEq} (renameForward renaming actor) rightStamp right)
putLiveStampsMatch nameEq mapping renaming actor leftStamp rightStamp left right stamps old selected =
  case decEq @{nameEq} selected actor of
    Yes Refl => rewrite lookupPutCurrentSelf nameEq actor leftStamp left in
      trans (lookupPutCurrentSelf nameEq (renameForward renaming actor) rightStamp right)
        (cong Just (sym stamps))
    No different => rewrite lookupPutCurrentOther nameEq selected actor different leftStamp left in
      trans (lookupPutCurrentOther nameEq (renameForward renaming selected) (renameForward renaming actor)
        (otherNameImage renaming different) rightStamp right) (old selected)

0 deleteLiveStampsMatch : {name : Type} -> (nameEq : DecEq name) ->
  (mapping : RegistrationGenerationBijection name) -> (renaming : NameBijection name) ->
  (actor : name) -> (left, right : GenerationEnvironment name) ->
  GenerationEnvironmentNamesUnique left -> GenerationEnvironmentNamesUnique right ->
  LiveStampsMatch nameEq mapping renaming left right ->
  LiveStampsMatch nameEq mapping renaming
    (deleteCurrentGeneration @{nameEq} actor left)
    (deleteCurrentGeneration @{nameEq} (renameForward renaming actor) right)
deleteLiveStampsMatch nameEq mapping renaming actor left right leftUnique rightUnique old selected =
  case decEq @{nameEq} selected actor of
    Yes Refl => rewrite lookupDeleteCurrentSelf nameEq actor left leftUnique in
      lookupDeleteCurrentSelf nameEq (renameForward renaming actor) right rightUnique
    No different => rewrite lookupAdvanceGenerationOther {key = Unit} {value = \_ => Unit}
      {world = Unit} {error = Unit} nameEq Z (ORemove actor) selected different left in
      trans (lookupAdvanceGenerationOther {key = Unit} {value = \_ => Unit} {world = Unit} {error = Unit}
        nameEq Z (ORemove (renameForward renaming actor)) (renameForward renaming selected)
        (otherNameImage renaming different) right) (old selected)

0 stageLiveStampsMatch :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {mapping : RegistrationGenerationBijection name} -> {renaming : NameBijection name} ->
  {leftOrdinal, rightOrdinal : Nat} ->
  {leftLive, rightLive, leftNext, rightNext : GenerationEnvironment name} ->
  {leftBefore, rightBefore, leftAfter, rightAfter : SystemState name key value world error} ->
  O20StampedStage name key world error value nameEq keyEq mapping renaming
    leftOrdinal rightOrdinal leftLive rightLive leftNext rightNext leftBefore rightBefore leftAfter rightAfter ->
  LiveStampsMatch nameEq mapping renaming leftLive rightLive ->
  LiveStampsMatch nameEq mapping renaming leftNext rightNext
stageLiveStampsMatch (StampedBeginStage _ _ _ _ _ _ _ _ _ _ _) old = old
stageLiveStampsMatch
  (StampedAdvanceStage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) old = old
stageLiveStampsMatch (StampedEmptyFinishStage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) old = old
stageLiveStampsMatch (StampedRetireStage _ _ _ _ _ _ _ _ _ _ _ _ _ _) old = old
stageLiveStampsMatch {mapping} {leftOrdinal} {rightOrdinal} {leftLive} {rightLive}
  (StampedInsertStage nameEq _ renaming actor _ _ _ _ _ _ _ _ _ _ _ _ matched) old =
  putLiveStampsMatch nameEq mapping renaming actor
    (MkRegistrationGeneration actor leftOrdinal) (MkRegistrationGeneration (renameForward renaming actor) rightOrdinal)
    leftLive rightLive matched old
stageLiveStampsMatch {mapping} {leftLive} {rightLive}
  (StampedRemoveStage nameEq _ renaming actor leftUnique rightUnique _ _ _ _ _ _) old =
  deleteLiveStampsMatch nameEq mapping renaming actor leftLive rightLive leftUnique rightUnique old

0 historyLiveStampsMatch :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {mapping : RegistrationGenerationBijection name} -> {renaming : NameBijection name} ->
  {wordInitial, leftWordFinal, rightWordFinal : SystemState name key value world error} ->
  {leftWord : Transitions wordInitial leftWordFinal} -> {rightWord : Transitions wordInitial rightWordFinal} ->
  {leftLive, rightLive, leftFinalLive, rightFinalLive : GenerationEnvironment name} ->
  {leftBefore, rightBefore, leftAfter, rightAfter : SystemState name key value world error} ->
  O20OccurrenceStampedHistory name key world error value nameEq keyEq mapping renaming
    leftWord rightWord leftLive rightLive leftFinalLive rightFinalLive leftBefore rightBefore leftAfter rightAfter ->
  LiveStampsMatch nameEq mapping renaming leftLive rightLive ->
  LiveStampsMatch nameEq mapping renaming leftFinalLive rightFinalLive
historyLiveStampsMatch OccurrenceHistoryEnd known = known
historyLiveStampsMatch (OccurrenceHistoryMore stage _ _ _ _ _ _ rest) known =
  historyLiveStampsMatch rest (stageLiveStampsMatch stage known)

||| Exact live lookup correspondence from empty, at the same occurrence
||| synchronization used by the endpoint effect/control fold. A mapped live
||| birth ordinal cannot be silently replaced by some other ordinal of the
||| correct raw name; matches are transported through Insert and Remove.
export
0 o20ModuloLiveStampsMatch :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {leftWord : Transitions initial leftFinal} -> {rightWord : Transitions initial rightFinal} ->
  {mapping : RegistrationGenerationBijection name} ->
  (synchronization : O20HistorySynchronizationModulo name key world error value nameEq keyEq mapping leftWord rightWord) ->
  LiveStampsMatch nameEq mapping (moduloBijection synchronization)
    (moduloLeftLive synchronization) (moduloRightLive synchronization)
o20ModuloLiveStampsMatch synchronization = historyLiveStampsMatch (moduloStages synchronization) (\selected => Refl)

0 historyFixedRuntimeCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {mapping : RegistrationGenerationBijection name} -> {renaming : NameBijection name} ->
  {wordInitial, leftWordFinal, rightWordFinal : SystemState name key value world error} ->
  {leftWord : Transitions wordInitial leftWordFinal} -> {rightWord : Transitions wordInitial rightWordFinal} ->
  {leftLive, rightLive, leftFinalLive, rightFinalLive : GenerationEnvironment name} ->
  {leftBefore, rightBefore, leftAfter, rightAfter : SystemState name key value world error} ->
  O20OccurrenceStampedHistory name key world error value nameEq keyEq mapping renaming
    leftWord rightWord leftLive rightLive leftFinalLive rightFinalLive leftBefore rightBefore leftAfter rightAfter ->
  O20StampedCut name key world error value nameEq mapping renaming leftLive rightLive leftBefore rightBefore ->
  O20AllNameCut name key world error value nameEq renaming leftAfter rightAfter
historyFixedRuntimeCut OccurrenceHistoryEnd known = stampedRuntime known
historyFixedRuntimeCut (OccurrenceHistoryMore stage _ _ _ _ _ _ rest) known =
  historyFixedRuntimeCut rest (o20StampedStageCut stage known)

||| Retain the checked synchronization's very same raw-name index through the
||| runtime fold, alongside the exact live generation matching above.
export
0 o20ModuloFixedRuntimeCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {leftWord : Transitions initial leftFinal} -> {rightWord : Transitions initial rightFinal} ->
  {mapping : RegistrationGenerationBijection name} ->
  (synchronization : O20HistorySynchronizationModulo name key world error value nameEq keyEq mapping leftWord rightWord) ->
  bindings (registry initial) = [] ->
  O20AllNameCut name key world error value nameEq (moduloBijection synchronization) leftFinal rightFinal
o20ModuloFixedRuntimeCut {nameEq} {initial} synchronization empty =
  historyFixedRuntimeCut (moduloStages synchronization)
    (MkO20StampedCut (o20AllNameEmptyOrigin nameEq (moduloBijection synchronization) initial empty)
      (\selected, stamp, found => absurd found) (\selected, stamp, found => absurd found))
