module DGamma.R256TriplePositive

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
import DGamma.R256BuildTripleCertificate
import DGamma.R256InterpretSemanticRoute
import DGamma.R256SemanticCertificate
import DGamma.R256VerifySemanticCertificate

%default total
%unbound_implicits off

||| Closed exact application of the new generic interpreter to the R252 route.
||| Proof by structural certificate; no equality with a separately run tape.
public export
0 r256TriplePositive :
  (output : R252RouteOutput Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq [0,3,1,2,4] [0,3,2,4,1]
     r252TripleTape r252TripleBlocks r252TripleReplay **
    (R256SemanticCertificate r45Protocol r45NameEq r45KeyEq r252TripleRoute r252TripleTape r252TripleBlocks
       r252TripleReplay r252TripleUnique output,
     r256InterpretSemanticRoute r45Protocol r45NameEq r45KeyEq r252TripleRoute r252TripleTape r252TripleBlocks
       r252TripleReplay r252TripleUnique = Right output))
r256TriplePositive = case r256BuildTripleCertificate r252TripleReplay r252TripleUnique of
  (output ** verified) => (output ** (verified, r256VerifySemanticCertificate verified))
