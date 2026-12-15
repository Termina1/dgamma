module DGamma.R255TripleSecondOwners

import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R254DistinctHeadPair
import DGamma.R254SwapOrderOwners
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the actors of any certificate for the exact second request,
||| without running nomination or reducing any returned record.
public export
0 r255TripleSecondOwners :
  (swap : AdjacentActorOrderSwap Nat [0,3,2,1,4] [0,3,2,4,1]) ->
  (actorLeft swap = 1, actorRight swap = 4)
r255TripleSecondOwners swap = split (justInjective (sym (r254SwapOrderOwners r45NameEq swap)))
  where
    0 split : {left, right : Nat} -> (left, right) = the (Nat, Nat) (1, 4) -> (left = 1, right = 4)
    split Refl = (Refl, Refl)
