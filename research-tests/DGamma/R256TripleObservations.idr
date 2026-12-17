module DGamma.R256TripleObservations

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252RouteFinite
import DGamma.R252RouteOutput
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleRoute
import DGamma.R252TripleTape
import DGamma.R255SecondReturnLabelWord
import DGamma.R256SemanticCertificate

%default total
%unbound_implicits off

||| Readbacks indexed by the same interpreter output as the certificate.
||| No equality between the final state and an independent trace is needed.
public export
record R256TripleObservations
  (premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape)
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape) where
  constructor R256ObservedTriple
  observedOutput : R252RouteOutput Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq [0,3,1,2,4] [0,3,2,4,1]
     r252TripleTape r252TripleBlocks premises
  0 observedCertificate : R256SemanticCertificate r45Protocol r45NameEq r45KeyEq r252TripleRoute r252TripleTape
    r252TripleBlocks premises unique observedOutput
  0 observedCrossings : finiteAdjacentSwapNodeCount (r252RouteFinite observedOutput) = 8
  0 observedWord : o19ActionWord (routeTrace observedOutput) = r255SecondReturnLabelWord
  0 observedExternal : SameExternalOrchestration r45NameEq r252TripleTape (routeTrace observedOutput)
