module DGamma.R250PairedTape

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250RightFirstCuts
import DGamma.R250MovedSuffix
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Two native tapes on the identical prefix and common actual endpoint.
public export
0 r250PairedTape : Bool -> Transitions (r250Cut 0) (r250Cut 12)
r250PairedTape side = r250WithCommonPrefix (r250MovedSuffix side)
