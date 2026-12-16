module DGamma.CP5NativeCanonicalDomain

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignControlCore
import DGamma.CP5L3R6CurrentCanonicalWithdrawal
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R1ClassifiedBirth
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R23PhysicalClassification
import DGamma.CP5L3R26ClosingCutDiscardMember
import DGamma.CP5L3R39ClassifyExactBirth
import DGamma.CP5O20ChainCurrentDisappearanceSpike
import DGamma.CP5O20CurrentNameRebaseSpike
import DGamma.CP5O20DiscardedBirthOriginSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5O20DeletionDisappearanceSpike
import DGamma.CP5UniqueRawNameInsertions
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| For a current name, a classified closing birth cannot remain in the
||| guard-preserving canonical registry. Selection is the actual deletion
||| chain's, rather than a choice of cross-trace alignment.
0 nativeClassifiedCanonicalAbsent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq trace) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq trace ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  CurrentGenerationBirth name key world error value trace actor stamp ->
  DeletedGenerationClassification name key world error value nameEq trace stamp ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor
    (registry (canonicalFinal (canonicalSchedule capital))) = Nothing
nativeClassifiedCanonicalAbsent {name} {key} {world} {error} {value} nameEq keyEq protocol trace capital unique actor stamp birth classified =
  o20ReducedAbsenceSurvivesSorting nameEq keyEq trace capital actor
    (replace {p = \selected => lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected
      (registry (reducedFinal (capitalReduction capital))) = Nothing}
      (cong generationName (currentBirthStampExact birth))
      (o20ClassifiedChainAbsent name key world error value protocol nameEq keyEq (the (DecEq (RegistrationGeneration name)) %search)
        trace (reducedTrace (capitalReduction capital)) (capitalPremises capital)
        (reductionDeletionDerivation (capitalReduction capital)) (reducedClosingFree (capitalReduction capital))
        unique stamp classified))

||| A present original birth survives at its actual canonical name unless
||| that exact generation was classified closing. The raw-name exception in
||| the endpoint relation is converted to a birth stamp by raw uniqueness.
0 nativeUnclassifiedCanonicalPresent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq trace) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq trace ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry finalState) = Just cell ->
  (stamp : RegistrationGeneration name) ->
  CurrentGenerationBirth name key world error value trace actor stamp ->
  Not (DeletedGenerationClassification name key world error value nameEq trace stamp) ->
  ForeignRelatedFiberFound name key world error value nameEq actor (registry finalState)
    (registry (canonicalFinal (canonicalSchedule capital))) cell
nativeUnclassifiedCanonicalPresent {nameEq} {finalState} capital unique actor cell found stamp birth notClassified =
  foreignControlLookupFound nameEq actor (registry finalState) (registry (canonicalFinal (canonicalSchedule capital)))
    cell found (endpointControlsOutside (canonicalEndpoint (canonicalSchedule capital)) actor
      (\withdrawn => notClassified (canonicalWithdrawnClassified capital stamp
        (l3r6CurrentCanonicalWithdrawal capital unique actor withdrawn stamp birth))))

||| Canonical residence rules out every discarded current stamp in the
||| actual original activation scan, whether or not its original fiber is
||| childless enough for the vestigial packet.
0 nativeCanonicalCurrentRetained :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex trace index events ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq trace) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq trace ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry (canonicalFinal (canonicalSchedule capital))) = Just cell ->
  (stamp : RegistrationGeneration name **
    (lookupCurrentGeneration @{nameEq} actor (indexedLiveGenerations index) = Just stamp,
     Not (Elem stamp (indexedDeletedGenerations index))))
nativeCanonicalCurrentRetained {name} {key} {world} {error} {value} nameEq keyEq protocol trace {index} {events} scan capital unique actor cell present =
  case o20CanonicalPresentOriginalControl name key world error value nameEq keyEq protocol trace capital actor cell present of
    MkForeignRelatedFiberFound origin found _ => case l3r23NativeGenerationProjection scan of
      (last ** indexed) => case currentDomainFromEmptyScan name key world error value nameEq keyEq trace last
        (indexedLiveGenerations index) indexed (replayAligned (chainReplayCapital (capitalPremises capital)))
        (replayInitialEmpty (chainReplayCapital (capitalPremises capital))) actor origin found of
        (stamp ** live) => (stamp ** (live, \member => absurd (trans (sym present)
          (nativeClassifiedCanonicalAbsent nameEq keyEq protocol trace capital unique actor stamp
            (currentBirthFromGenerationScan name key world error value nameEq trace last (indexedLiveGenerations index)
              indexed actor stamp live)
            (o20DiscardedOriginClassified name key world error value nameEq trace stamp
              (o20NativeDiscardedOrigin name key world error value nameEq Z emptyRegistrationIndex
                trace index events scan stamp member))))))

||| A non-discarded generated birth is represented in the native retained
||| word at its exact ordinal, not merely by an event of the same raw name.
0 nativeRetainedEvent :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} -> {trace : Transitions initial finalState} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  (scan : O20NativeActivationScan nameEq Z emptyRegistrationIndex trace index events) ->
  {actor, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration actor parent component trace) ->
  Not (Elem (registrationGeneration birth) (indexedDeletedGenerations index)) ->
  (event : RegistrationEvent name key world error value **
    (Elem event events, eventChild event = actor, eventParent event = parent,
     eventComponent event = component, eventChildGeneration event = registrationGeneration birth))
nativeRetainedEvent scan birth retained = case l3r39ClassifyExactBirth scan birth of
  Left member => member
  Right closed => absurd (retained (l3r26ClosingCutDiscardMember scan closed))

||| A root's actual insertion excludes a classified generated birth at its
||| current stamp. Raw uniqueness applies to the two real Insert occurrences.
0 nativeRootRejectsClassification :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} -> {trace : Transitions initial finalState} ->
  UniqueRawNameInsertions name key world error value nameEq keyEq trace ->
  {stamp : RegistrationGeneration name} -> (component : Component key value world error) ->
  LocatedActionOccurrence (OInsert (generationName stamp) Root component) trace ->
  Not (DeletedGenerationClassification name key world error value nameEq trace stamp)
nativeRootRejectsClassification {name} {key} {world} {error} {value} nameEq keyEq {trace} unique {stamp} component root classified =
  case l3r1ClassifiedInsertOccurrence classified of
    (child ** _) => case cong fst (uniqueRawBirthMetadata name key world error value nameEq keyEq trace unique
      (generationName stamp) Root (ChildOf (deletedParent classified)) component (deletedComponent classified) root child) of
      Refl impossible
