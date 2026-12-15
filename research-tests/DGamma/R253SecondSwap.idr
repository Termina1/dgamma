module DGamma.R253SecondSwap

import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R247SupportWordDecision
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R251ReadJust
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The second nomination, read from the exact list decision used by the R252 second request.
public export
0 r253SecondSwap : AdjacentActorOrderSwap Nat [0,3,2,1,4] [0,3,2,4,1]
r253SecondSwap = fst (r251ReadJust (r248FindAdjacentOrderSwap r45NameEq [0,3,2,1,4] [0,3,2,4,1]) Refl)
