module DGamma.R252TripleBlocks

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R251SerialDecomposition
import DGamma.R251RootLeading
import DGamma.R252TripleAfterRoots
import DGamma.R252TripleCoverage
import DGamma.R252TripleCut
import DGamma.R252TripleRosterUnique
import DGamma.R252TripleTape
import DGamma.R252TripleTiling

%default total
%unbound_implicits off

||| O19 source geometry arises from the R251 serial tiler on this tape.
public export
0 r252TripleBlocks : ActorBlockDecomposition Nat R45Key Unit String R45Value r45NameEq r45KeyEq [0,3,1,2,4] r252TripleTape
r252TripleBlocks = r251SerialDecomposition r252TripleTiling r252TripleTape Refl r252TripleRosterUnique r252TripleCoverage
