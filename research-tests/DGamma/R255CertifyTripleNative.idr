module DGamma.R255CertifyTripleNative

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R246OperationalFinite
import DGamma.R248CheckLegacyBlocks
import DGamma.R248SelectLegacyAdjacent
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleFirstQuery
import DGamma.R252TripleSecondQuery
import DGamma.R252TripleTape
import DGamma.R253SecondSwap
import DGamma.R254SecondGuardEquivalence
import DGamma.R255ActualSecondReturnWord
import DGamma.R255SelectSemanticAdjacent
import DGamma.R255TripleEightCrossings
import DGamma.R255TripleNativeCertificate
import DGamma.R255TripleOriginsLegacy
import DGamma.R255TripleSemanticSecondQuery
import DGamma.R255TripleSemanticTwoSelected
import DGamma.R255TwoReplayOperational
import Data.List.Elem
import Data.Maybe

%default total
%unbound_implicits off

||| Bundle exact selector provenance and finite observations without
||| comparing the caller's exact first return to an independent replay.
public export
0 r255CertifyTripleNative :
  (premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape) ->
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape) ->
  R255TripleNativeCertificate premises unique
r255CertifyTripleNative premises unique =
  case r255TripleSemanticTwoSelected premises unique of
    (swap ** firstSafe ** first ** secondSafe ** second ** (firstExact, secondExact)) =>
      MkR255TripleNativeCertificate {premises} {unique} swap firstSafe first firstExact secondSafe second secondExact
        (r254SecondGuardEquivalence first unique)
        (r255TwoReplayOperational first second) (r255TripleEightCrossings first second) (r255ActualSecondReturnWord first second)
        (o19FiniteSameExternalInputs r45NameEq (r246OperationalFinite (r255TwoReplayOperational first second)))
        (blockSwapUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq second
          (blockSwapUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq first unique))
