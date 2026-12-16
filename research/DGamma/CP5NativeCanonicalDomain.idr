module DGamma.CP5NativeCanonicalDomain

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignControlCore
import DGamma.CP5L3R6CurrentCanonicalWithdrawal
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5O20ChainCurrentDisappearanceSpike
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
