module DGamma.CP5L3R30RightLiveNames

import DGamma.CP3
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exhaust the raw keys of the actual right live roster.
public export
0 l3r30RightLiveNames : (actor : Nat) -> {stamp : RegistrationGeneration Nat} ->
  lookupCurrentGeneration @{the (DecEq Nat) %search} actor
    [(0, MkRegistrationGeneration 0 0), (2, MkRegistrationGeneration 2 4)] = Just stamp ->
  Either (actor = 0) (actor = 2)
l3r30RightLiveNames Z _ = Left Refl
l3r30RightLiveNames (S Z) found = case found of Refl impossible
l3r30RightLiveNames (S (S Z)) _ = Right Refl
l3r30RightLiveNames (S (S (S _))) found = case found of Refl impossible
