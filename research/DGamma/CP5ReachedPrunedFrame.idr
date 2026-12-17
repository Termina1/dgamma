module DGamma.CP5ReachedPrunedFrame

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R1ClassifiedBirth
import DGamma.CP5O20ChainCurrentDisappearanceSpike
import DGamma.CP5O20DiscardedBirthOriginSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedPruning
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5VestigialPruning
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Endpoint frame obtained by leaf-pruning the authenticated discarded
||| generations, without comparing a replay or even constructing one.
public export
record ReachedPrunedFrame
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, finalState : SystemState name key value world error}
  (original : Transitions initial finalState) where
  constructor MkReachedPrunedFrame
  prunedFrameFinal : SystemState name key value world error
  0 prunedFramePhysical : ReachedTapeData nameEq keyEq protocol original
  prunedFrameEndpoint : CanonicalEndpointRelation name key world error value nameEq keyEq finalState prunedFrameFinal
  0 prunedFrameWithdrawnClassified : (stamp : RegistrationGeneration name) ->
    Elem stamp (endpointWithdrawnGenerations prunedFrameEndpoint) ->
    DeletedGenerationClassification name key world error value nameEq original stamp
  0 prunedFrameClassifiedAbsent : (stamp : RegistrationGeneration name) ->
    DeletedGenerationClassification name key world error value nameEq original stamp ->
    lookupFiber {name} {key} {value} {world} {error} @{nameEq} (generationName stamp)
      (registry prunedFrameFinal) = Nothing


0 namesInclude : {name : Type} -> {stamp : RegistrationGeneration name} -> {stamps : List (RegistrationGeneration name)} ->
  Elem stamp stamps -> Elem (generationName stamp) (map generationName stamps)
namesInclude Here = Here
namesInclude (There later) = There (namesInclude later)

public export
0 reachedPrunedFrame : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, final : SystemState name key value world error} -> {trace : Transitions first final} ->
  (physical : ReachedTapeData nameEq keyEq protocol trace) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  (scan : ReachedPruneScan nameEq trace index events) ->
  (pruning : PrunedRegistry name key world error value nameEq (closingNames index) (closingNames index) (registry final)) ->
  ReachedPrunedFrame {protocol} {nameEq} {keyEq} trace
reachedPrunedFrame {name} {key} {world} {error} {value} {nameEq} {final} {trace} physical {index} {events} scan pruning =
  MkReachedPrunedFrame (MkSystemState (worldState final) (prunedRegistry pruning)) physical
    (reachedPruningEndpoint physical scan pruning)
    (\stamp, member => o20DiscardedOriginClassified name key world error value nameEq trace stamp
      (o20NativeDiscardedOrigin name key world error value nameEq Z emptyRegistrationIndex trace index events
        (reachedBirthScan scan) stamp member))
    (\stamp, closed => prunedMissing pruning (generationName stamp) (namesInclude (classInScanner scan stamp closed)))

||| When a current birth is withdrawn, raw uniqueness identifies the stamp
||| justified by the endpoint relation with the authentic current stamp.
export
0 reachedPrunedWithdrawalClassifies :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalState : SystemState name key value world error} ->
  {original : Transitions initial finalState} ->
  (frame : ReachedPrunedFrame {protocol} {nameEq} {keyEq} original) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq original ->
  (actor : name) -> Elem actor (endpointWithdrawnNames (prunedFrameEndpoint frame)) ->
  (stamp : RegistrationGeneration name) -> CurrentGenerationBirth name key world error value original actor stamp ->
  DeletedGenerationClassification name key world error value nameEq original stamp
reachedPrunedWithdrawalClassifies {name} {key} {world} {error} {value} {nameEq} {original} frame unique actor omitted stamp current =
  case endpointNameHasWithdrawnGeneration (prunedFrameEndpoint frame) actor omitted of
    (ordinal ** member) => atStamp ordinal (prunedFrameWithdrawnClassified frame (MkRegistrationGeneration actor ordinal) member)
  where
    0 atStamp : (ordinal : Nat) -> DeletedGenerationClassification name key world error value nameEq original
      (MkRegistrationGeneration actor ordinal) -> DeletedGenerationClassification name key world error value nameEq original stamp
    atStamp ordinal classified = case l3r1ClassifiedInsertOccurrence classified of
      (birth ** exact) => replace {p = DeletedGenerationClassification name key world error value nameEq original}
        (sym (trans (currentBirthStampExact current) (trans (cong (MkRegistrationGeneration actor)
          (uniqueInsertionPosition unique actor (currentBirthParent current) (ChildOf (deletedParent classified))
            (currentBirthComponent current) (deletedComponent classified) (currentLocatedBirth current) birth)) exact))) classified
