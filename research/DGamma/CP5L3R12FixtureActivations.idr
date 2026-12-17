module DGamma.CP5L3R12FixtureActivations

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12RawDiscardIndex
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Only the raw prefixes are reduced. The symbolic retirement order is
||| beyond all three births, and no LTS state or tape is normalized here.
public export
0 l3r12FixtureActivations : (side : Bool) ->
  (eventParentActivation (registrationEventAt @{the (DecEq Nat) %search} 2
     (l3r12RawDiscardIndex (the (DecEq Nat) %search) 2 0 emptyRegistrationIndex (l3r7FixtureWord side))
     1 0 (l3r7FixtureComponent 1)) = Just (MkRegistrationActivation (MkRegistrationGeneration 0 0) 1),
   eventParentActivation (registrationEventAt @{the (DecEq Nat) %search} 4
     (l3r12RawDiscardIndex (the (DecEq Nat) %search) 4 0 emptyRegistrationIndex (l3r7FixtureWord side))
     2 0 (l3r7FixtureComponent 2)) = Just (MkRegistrationActivation (MkRegistrationGeneration 0 0) 1),
   eventParentActivation (registrationEventAt @{the (DecEq Nat) %search} 8
     (l3r12RawDiscardIndex (the (DecEq Nat) %search) 8 0 emptyRegistrationIndex (l3r7FixtureWord side))
     3 1 (l3r7FixtureComponent 3)) = Just (MkRegistrationActivation (MkRegistrationGeneration 1 2) 7))
l3r12FixtureActivations side = (Refl, Refl, Refl)
