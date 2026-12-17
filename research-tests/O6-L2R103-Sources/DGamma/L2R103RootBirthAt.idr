module DGamma.L2R103RootBirthAt

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| The actual checked Root birth, not an insertion reconstructed from a
||| name or a scheduling request. Read edge dictionaries from the occurrence.
public export
record RootBirthAt {name, key, world, error : Type} {value : key -> Type}
  {first, last : SystemState name key value world error}
  (run : Transitions first last) (slot : Nat) where
  constructor MkRootBirthAt
  birthRoot : name
  birthComponent : Component key value world error
  rootOccurrence : LocatedActionOccurrence (OInsert birthRoot Root birthComponent) run
  preBirthTrail : DGamma.CP3.AvailabilityTrace name key world error value
    (beforeActionOccurrence rootOccurrence)
  0 rootAtSlot : locatedActionOrdinal rootOccurrence = slot
