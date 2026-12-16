module DGamma.CP5L3R70ClosingForestCanonical

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R13EmptySupportOrder
import DGamma.CP5L3R14EmptySortedIdentity
import DGamma.CP5L3R14NoBirthAccountingLaws
import DGamma.CP5L3R14NoGeneratedUnderEmptyCoverage
import DGamma.CP5L3R70ClosingForest
import DGamma.CP5L3R70ClosingForestPlacement
import DGamma.CP5L3R70ClosingForestProtocol
import DGamma.CP5L3R70ClosingForestReduction
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

0 forestSorted : (side : Bool) -> (reduction : ForestReduction side) ->
  SortedClosingFreeTrace Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys
    (reducedTrace reduction) (forestOrdering side reduction)
forestSorted side reduction = l3r14EmptySortedIdentity forestProtocol forestNames forestKeys
  (reducedTrace reduction) (chainReplayCapital (reducedPremises reduction))
  (orderedSupportLinearization (forestOrdering side reduction))
  (forestReductionCoverage side reduction) (forestPlacement side reduction)

0 forestSupportTransport : (side : Bool) -> (reduction : ForestReduction side) ->
  CanonicalSupportTransport Nat Void Unit Void (const Unit) forestNames forestKeys
    (forestFinal side) (reducedFinal reduction) (cumulativeEndpoint reduction) []
forestSupportTransport side reduction = canonicalSupportTransportSpike forestNames forestKeys
  (forestTrace side) (reducedTrace reduction) (cumulativeEndpoint reduction)
  (cumulativeRegistrationAccounting reduction) []
  (orderedSupportLinearization (forestOrdering side reduction))
  (l3r13EmptySupportOrder forestNames forestKeys (forestFinal side) (forestUnsupported side))

0 forestAccounting : (side : Bool) -> (reduction : ForestReduction side) ->
  OneTraceOrchestrationAccounting Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys
    (forestTrace side) reduction (forestOrdering side reduction) (forestSorted side reduction)
forestAccounting side reduction = deletionSortingOrchestrationAccountingSpike forestNames forestKeys forestProtocol
  (forestTrace side) reduction (forestOrdering side reduction) (forestSorted side reduction)
  (cumulativeEndpoint reduction) Refl
  (l3r14NoBirthAccountingLaws (cumulativeRegistrationAccounting reduction)
    (deletionSortingOccurrenceCorrespondence reduction (forestSorted side reduction))
    (l3r14NoGeneratedUnderEmptyCoverage forestNames forestKeys forestProtocol
      (chainReplayCapital (reducedPremises reduction)) (forestReductionCoverage side reduction)))

0 forestCanonicalFrom : (side : Bool) -> (reduction : ForestReduction side) ->
  IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace side)
forestCanonicalFrom side reduction = independentCanonicalScheduleSpike forestNames forestKeys forestProtocol
  (forestTrace side) (forestPremises side) reduction (forestOrdering side reduction) (forestSorted side reduction)
  (forestSupportTransport side reduction) (forestAccounting side reduction)

||| Both canonical schedules come from the actual deletion and accounting
||| producers. The support order is empty, the sorter is done, and its
||| placement certificate is the stronger native guard-preserving one.
export
0 forestCanonical : (side : Bool) ->
  IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace side)
forestCanonical side = forestCanonicalFrom side (forestReduction side)
