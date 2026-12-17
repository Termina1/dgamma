module DGamma.R256BuildTripleCertificate

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252OrderRoute
import DGamma.R252RouteOutput
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleRoute
import DGamma.R252TripleTape
import DGamma.R253SecondSwap
import DGamma.R256LegacyObstruction
import DGamma.R256SelectionFailure
import DGamma.R256SelectSemanticAdjacent
import DGamma.R256SemanticCertificate
import DGamma.R256TripleFirstSelected
import DGamma.R256TripleSecondSelected
import Data.List.Elem

%default total
%unbound_implicits off

||| Build an exact semantic interpreter certificate on the actual R252 input.
||| Both steps are the new selector's returns on successive native tapes.
public export
0 r256BuildTripleCertificate :
  (premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape) ->
  (unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape) ->
  (output : R252RouteOutput Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq [0,3,1,2,4] [0,3,2,4,1]
     r252TripleTape r252TripleBlocks premises **
    R256SemanticCertificate r45Protocol r45NameEq r45KeyEq r252TripleRoute r252TripleTape r252TripleBlocks premises unique output)
r256BuildTripleCertificate premises unique =
  case r256TripleFirstSelected premises unique of
    (swap ** safety ** first ** choseFirst) =>
      case r256TripleSecondSelected first unique of
        (secondSafety ** second ** choseSecond) =>
          (_ ** R256SemanticStep swap safety first choseFirst
            (R256SemanticStep r253SecondSwap secondSafety second choseSecond R256SemanticDone))
