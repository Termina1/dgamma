module DGamma.R253FirstSwap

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

||| The first nomination, read from the exact list decision used by R252.
public export
0 r253FirstSwap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]
r253FirstSwap = fst (r251ReadJust (r248FindAdjacentOrderSwap r45NameEq [0,3,1,2,4] [0,3,2,1,4]) Refl)
