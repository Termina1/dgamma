module DGamma.R252TripleCoverage

import DGamma.Calculus
import DGamma.Core
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R221BABlockShape
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R251ChildEpisode
import DGamma.R251FinishEpisode
import DGamma.R251ParentEpisode
import DGamma.R251ReadJust
import DGamma.R251RootLeading
import DGamma.R251SerialEpisode
import DGamma.R252ThirdRootGap
import DGamma.R252TripleAfterRoots
import DGamma.R252TripleCut
import DGamma.R252TripleEpisodes
import DGamma.R252TripleTails
import DGamma.R252TripleTape
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Inspect all fifteen native actions of the sole source tape.
public export
0 r252TripleCoverage : LifecycleActorsCovered [0,3,1,2,4] r252TripleTape
r252TripleCoverage = fst (r251ReadJust (r221CheckCoverage r45NameEq [0,3,1,2,4] r252TripleTape) Refl)
