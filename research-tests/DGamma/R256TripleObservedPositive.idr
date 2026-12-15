module DGamma.R256TripleObservedPositive

import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleReplay
import DGamma.R252TripleRoute
import DGamma.R252TripleTape
import DGamma.R252TripleUnique
import DGamma.R256BuildTripleObservations
import DGamma.R256InterpretSemanticRoute
import DGamma.R256TripleObservations
import DGamma.R256VerifySemanticCertificate

%default total
%unbound_implicits off

||| Close the observed fixture and retain the exact interpreter equation on
||| the very output whose crossing count, word and external inputs are read.
public export
0 r256TripleObservedPositive :
  (observations : R256TripleObservations r252TripleReplay r252TripleUnique **
    r256InterpretSemanticRoute r45Protocol r45NameEq r45KeyEq r252TripleRoute r252TripleTape r252TripleBlocks
      r252TripleReplay r252TripleUnique = Right (observedOutput observations))
r256TripleObservedPositive =
  observe (r256BuildTripleObservations r252TripleReplay r252TripleUnique)
  where
    0 observe : (observations : R256TripleObservations r252TripleReplay r252TripleUnique) ->
      (exactObservations : R256TripleObservations r252TripleReplay r252TripleUnique **
        r256InterpretSemanticRoute r45Protocol r45NameEq r45KeyEq r252TripleRoute r252TripleTape r252TripleBlocks
          r252TripleReplay r252TripleUnique = Right (observedOutput exactObservations))
    observe observations = (observations ** r256VerifySemanticCertificate (observedCertificate observations))
