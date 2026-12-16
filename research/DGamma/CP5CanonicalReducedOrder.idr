module DGamma.CP5CanonicalReducedOrder

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O20WholeClosingJoinSpike
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

private
0 reflectStepOrder : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> (source : Transitions initial end) ->
  (premises : CanonicalizationPremises name key world error value protocol ne ke source) ->
  (candidate : DeletableClosingEpisode name key world error value ne ke source) ->
  (step : DeletionChainStep name key world error value protocol ne ke source premises candidate) ->
  {a, b : Action name key value world error} ->
  (left : LocatedActionOccurrence a (survivingTrace (deletionResult step))) ->
  (right : LocatedActionOccurrence b (survivingTrace (deletionResult step))) ->
  LT (locatedActionOrdinal (replayActionOrigin (deletionOccurrenceCorrespondence step) left))
     (locatedActionOrdinal (replayActionOrigin (deletionOccurrenceCorrespondence step) right)) ->
  LT (locatedActionOrdinal left) (locatedActionOrdinal right)
reflectStepOrder {name} {key} {world} {error} {value} ne ke protocol source premises candidate step left right ordered =
  use (deletionStepOperationalOccurrenceFoldSpike ne ke protocol source premises candidate (deletionResult step) (deletionProducerCapital step))
    (deletionOccurrenceCorrespondenceExact step)
  where
    0 use : (witness : DeletionOperationalOccurrenceCertificate name key world error value ne ke source
      (selectedActor candidate) (selectedEpisode candidate) (selectedRegistrations candidate) (selectedStartOrdinal candidate) (selectedStartLive candidate) (deletionResult step)) ->
      deletionOccurrenceCorrespondence step = deletionOperationalCorrespondence witness -> LT (locatedActionOrdinal left) (locatedActionOrdinal right)
    use witness exact = o20WholeEmbeddingReflectsSourceOrder (deletionResult step) (locatedActionOrdinal left) (locatedActionOrdinal right)
      (locatedActionOrdinal (replayActionOrigin (deletionOperationalCorrespondence witness) left))
      (locatedActionOrdinal (replayActionOrigin (deletionOperationalCorrespondence witness) right))
      (everySurvivingOccurrenceEmbedded witness left) (everySurvivingOccurrenceEmbedded witness right)
      (replace {p = \map => LT (locatedActionOrdinal (replayActionOrigin map left)) (locatedActionOrdinal (replayActionOrigin map right))} exact ordered)

||| Native reduction is an order-preserving subsequence of actual retained
||| occurrence sites. In particular original birth ordinals are a sound
||| deterministic tie coordinate for preserving parent-local birth order.
export
0 reductionReflectsSourceOrder : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, firstEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial firstEnd} -> {target : Transitions initial targetEnd} ->
  (deletion : ClosingFreeDeletionDerivation name key world error value protocol ne ke source target) ->
  {a, b : Action name key value world error} -> (left : LocatedActionOccurrence a target) -> (right : LocatedActionOccurrence b target) ->
  LT (locatedActionOrdinal (replayActionOrigin (closingFreeDeletionOccurrenceFold deletion) left))
     (locatedActionOrdinal (replayActionOrigin (closingFreeDeletionOccurrenceFold deletion) right)) ->
  LT (locatedActionOrdinal left) (locatedActionOrdinal right)
reductionReflectsSourceOrder ne ke protocol (ClosingFreeDeletionDone trace) left right ordered = ordered
reductionReflectsSourceOrder ne ke protocol (ClosingFreeDeletionStep source premises candidate step target rest) left right ordered =
  reductionReflectsSourceOrder ne ke protocol rest left right
    (reflectStepOrder ne ke protocol source premises candidate step
      (replayActionOrigin (closingFreeDeletionOccurrenceFold rest) left)
      (replayActionOrigin (closingFreeDeletionOccurrenceFold rest) right) ordered)
