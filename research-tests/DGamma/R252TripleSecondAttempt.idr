module DGamma.R252TripleSecondAttempt

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleFirstQuery
import DGamma.R252TripleFirstSelected
import DGamma.R252TripleReplay
import DGamma.R252TripleSecondQuery
import DGamma.R252TripleTape
import DGamma.R252TripleUnique
import Data.Maybe

%default total
%unbound_implicits off

||| Inspect whether the second selection passes on the exact returned
||| first replay. The Bool is an observation to be checked, not a proof.
public export
0 r252TripleSecondAttempt : Bool
r252TripleSecondAttempt = case fst (r252TripleFirstSelected r252TripleReplay r252TripleUnique) of
  (_ ** _ ** first) => isJust (r252TripleSecondQuery first r252TripleUnique)
