module DGamma.CP5L3R13CrossedCanonicalCapitalObligation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Remaining fixture input: both independent capitals at one common
||| protocol, on the actual original tapes. Neither an inhabitant nor a
||| refutation is provided. The unrestricted O21 obligation is unchanged.
public export
L3R13CrossedCanonicalCapitalObligation : Type
L3R13CrossedCanonicalCapitalObligation =
  (protocol : RegistrationProtocol Void (const Unit) Unit Void **
    ( IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol
        (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach False))),
      IndependentCanonicalSchedule Nat Void Unit Void (const Unit) protocol
        (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (DPair.snd (l3r7FixtureReach True)))))
