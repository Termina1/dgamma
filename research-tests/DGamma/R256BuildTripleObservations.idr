module DGamma.R256BuildTripleObservations

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R246OperationalFinite
import DGamma.R250NativeCuts
import DGamma.R252OrderRoute
import DGamma.R252RouteFinite
import DGamma.R252RouteOutput
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleRoute
import DGamma.R252TripleTape
import DGamma.R253SecondSwap
import DGamma.R255ActualSecondReturnWord
import DGamma.R255TripleEightCrossings
import DGamma.R255TwoReplayOperational
import DGamma.R256LegacyObstruction
import DGamma.R256PrependRouteOutput
import DGamma.R256SelectionFailure
import DGamma.R256SelectSemanticAdjacent
import DGamma.R256SemanticCertificate
import DGamma.R256TripleFirstSelected
import DGamma.R256TripleObservations
import DGamma.R256TripleSecondSelected
import Data.List.Elem

%default total
%unbound_implicits off

||| Produce finite fields at assembly, directly on the two exact packets,
||| rather than trying to invert an arbitrary indexed certificate.
public export
0 r256BuildTripleObservations :
  (premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape) ->
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape) ->
  R256TripleObservations premises unique
r256BuildTripleObservations premises unique =
  case r256TripleFirstSelected premises unique of
    (swap ** safety ** first ** choseFirst) =>
      case r256TripleSecondSelected first unique of
        (secondSafety ** second ** choseSecond) =>
          R256ObservedTriple _ (R256SemanticStep swap safety first choseFirst
            (R256SemanticStep r253SecondSwap secondSafety second choseSecond R256SemanticDone))
            (r255TripleEightCrossings first second) (r255ActualSecondReturnWord first second)
            (o19FiniteSameExternalInputs r45NameEq (r246OperationalFinite (r255TwoReplayOperational first second)))
