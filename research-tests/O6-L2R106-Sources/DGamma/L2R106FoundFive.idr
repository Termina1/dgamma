module DGamma.L2R106FoundFive

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| A physical witness on the checked tape, not just an index in a list.
public export
record FoundFive {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String}
    (0 tape : Transitions a z) (0 slot : Nat) where
  constructor MkFoundFive
  0 fiveParent : Parent Nat
  0 fivePayload : Component Bool (\_ => Unit) Unit String
  0 fiveSite : LocatedActionOccurrence (OInsert 5 fiveParent fivePayload) tape
  0 fiveAtSlot : locatedActionOrdinal fiveSite = slot
