module DGamma.R253SecondNomination

import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R247SupportWordDecision
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R248SwapOrderWitness
import DGamma.R251ReadJust
import DGamma.R253SecondSwap
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Pin the exact second nomination and its actual selected list positions.
||| This says nothing about either block's physical opening or width.
public export
0 r253SecondNomination :
  (r248FindAdjacentOrderSwap r45NameEq [0,3,2,1,4] [0,3,2,4,1] = Just r253SecondSwap,
   r248SwapOrderWitness r253SecondSwap = (There (There (There Here)), There (There (There (There Here))),
     BeforeThere (BeforeThere (BeforeThere (BeforeHere Here)))))
r253SecondNomination = (Refl, Refl)
