module DGamma.L2R112ChildSite

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| A location for the fixed raw name. Parent and payload are whatever
||| was actually inserted, not an extra filter on the scan.
public export
record ChildSite {0 name, key, world, error : Type} {0 value : key -> Type}
    {0 a, z : SystemState name key value world error} (0 tape : Transitions a z)
    (0 child : name) (0 ordinal : Nat) where
  constructor AtChildBirth
  0 actualParent : Parent name
  0 actualPayload : Component key value world error
  0 actualBirth : LocatedActionOccurrence (OInsert child actualParent actualPayload) tape
  0 actualOrdinal : locatedActionOrdinal actualBirth = ordinal
