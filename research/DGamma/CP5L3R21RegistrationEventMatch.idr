module DGamma.CP5L3R21RegistrationEventMatch

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedWord
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Historical CP3 event matching is independently checked at the fixed
||| generation map. The two actual activation Begin ordinals remain unequal.
public export
0 l3r21RegistrationEventMatch : RegistrationEventMatch (snd l3r21FixedMaps)
  (registrationEventAt @{the (DecEq Nat) %search} 3
    (l3r12RawDiscardIndex (the (DecEq Nat) %search) 3 0 emptyRegistrationIndex (l3r21RetainedWord False))
    1 0 (l3r7FixtureComponent 3))
  (registrationEventAt @{the (DecEq Nat) %search} 5
    (l3r12RawDiscardIndex (the (DecEq Nat) %search) 5 0 emptyRegistrationIndex (l3r21RetainedWord True))
    2 0 (l3r7FixtureComponent 3))
l3r21RegistrationEventMatch = MkRegistrationEventMatch Refl
  (MkRegistrationActivation (MkRegistrationGeneration 0 0) 2)
  (MkRegistrationActivation (MkRegistrationGeneration 0 0) 4) Refl Refl Refl Refl Refl
