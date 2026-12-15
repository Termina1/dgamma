module DGamma.R252ThirdRootGap

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Root4 really registers after the supported Child3, before all three
||| moved episodes. It is an external edge in the gap after the child.
public export
0 r252ThirdRootGap : Transitions (r252TripleCut 0) (r252TripleCut 1)
r252ThirdRootGap = MoreTransitions (Fired r45NameEq r45KeyEq (OInsert 4 Root r45Child) OInsertTag Refl) NoTransitions
