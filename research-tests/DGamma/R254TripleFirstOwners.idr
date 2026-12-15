module DGamma.R254TripleFirstOwners

import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R254DistinctHeadPair
import DGamma.R254SwapOrderOwners
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| On the R252 first order change, every valid adjacent order certificate
||| names 1 and 2. Applies directly to the certificate of the genuine return.
public export
0 r254TripleFirstOwners :
  (swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]) ->
  (actorLeft swap = 1, actorRight swap = 2)
r254TripleFirstOwners swap = split (justInjective (sym (r254SwapOrderOwners r45NameEq swap)))
  where
    0 split : {left, right : Nat} -> (left, right) = the (Nat, Nat) (1, 2) -> (left = 1, right = 2)
    split Refl = (Refl, Refl)
