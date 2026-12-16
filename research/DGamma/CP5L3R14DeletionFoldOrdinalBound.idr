module DGamma.CP5L3R14DeletionFoldOrdinalBound

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R14DeletionOrdinalBound
import Control.Relation
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose the physical bounds at the SAME occurrences chosen by the
||| exact deletion fold; in particular a source root at zero stays at zero.
public export
0 l3r14DeletionFoldOrdinalBound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceFinal, targetFinal : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> {target : Transitions initial targetFinal} ->
  (derivation : ClosingFreeDeletionDerivation name key world error value protocol nameEq keyEq source target) ->
  {action : Action name key value world error} -> (occurrence : LocatedActionOccurrence action target) ->
  LTE (locatedActionOrdinal occurrence)
    (locatedActionOrdinal (replayActionOrigin (closingFreeDeletionOccurrenceFold derivation) occurrence))
l3r14DeletionFoldOrdinalBound (ClosingFreeDeletionDone trace) occurrence = reflexive
l3r14DeletionFoldOrdinalBound {protocol} {nameEq} {keyEq}
  (ClosingFreeDeletionStep trace premises candidate step target rest) occurrence =
  transitive (l3r14DeletionFoldOrdinalBound rest occurrence)
    (one (replayActionOrigin (closingFreeDeletionOccurrenceFold rest) occurrence))
  where
    0 one : {action : Action name key value world error} ->
      (atMiddle : LocatedActionOccurrence action (survivingTrace (deletionResult step))) ->
      LTE (locatedActionOrdinal atMiddle) (locatedActionOrdinal (replayActionOrigin (deletionOccurrenceCorrespondence step) atMiddle))
    one atMiddle = l3r14DeletionOrdinalBound (deletionResult step)
      (replace {p = \correspondence => DeletionSurvivingOrdinalEmbedding (deletionResult step)
        (locatedActionOrdinal atMiddle) (locatedActionOrdinal (replayActionOrigin correspondence atMiddle))}
        (sym (deletionOccurrenceCorrespondenceExact step))
        (everySurvivingOccurrenceEmbedded (deletionStepOperationalOccurrenceFoldSpike nameEq keyEq protocol trace
          premises candidate (deletionResult step) (deletionProducerCapital step)) atMiddle))
