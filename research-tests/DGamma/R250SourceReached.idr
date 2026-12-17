module DGamma.R250SourceReached

import DGamma.R250SourceAligned
import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250SourceTrace
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The exact native tape reaches the final four-row endpoint from empty.
public export
0 r250SourceReached : ReachedFromEmpty Nat R45Key Unit String R45Value r45NameEq r45KeyEq (r250Cut 12)
r250SourceReached = MkReachedFromEmpty (r250Cut 0) r250SourceTrace r250SourceAligned Refl Refl
