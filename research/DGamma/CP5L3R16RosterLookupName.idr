module DGamma.CP5L3R16RosterLookupName

import DGamma.CP3
import DGamma.Metatheory
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Successful lookup in the actual four-stamp roster identifies its raw
||| name, including the impossible branch outside the four resident names.
public export
0 l3r16RosterLookupName : (actor : Nat) -> (stamp : RegistrationGeneration Nat) ->
  lookupCurrentGeneration @{the (DecEq Nat) %search} actor
    [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
     (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)] = Just stamp ->
  actor = generationName stamp
l3r16RosterLookupName Z stamp found = cong generationName (justInjective found)
l3r16RosterLookupName (S Z) stamp found = cong generationName (justInjective found)
l3r16RosterLookupName (S (S Z)) stamp found = cong generationName (justInjective found)
l3r16RosterLookupName (S (S (S Z))) stamp found = cong generationName (justInjective found)
l3r16RosterLookupName (S (S (S (S _)))) stamp found = case found of Refl impossible
