module DGamma.CP5L3R32LocatedGeneratedBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| A generated insertion on the original checked tape at the selected stamp.
||| Unlike a word membership, this fixes both the raw name and physical birth.
public export
record L3R32LocatedGeneratedBirth
  (name, key, world, error : Type) (value : key -> Type)
  {initial, finalState : SystemState name key value world error}
  (trace : Transitions initial finalState) (selected : name)
  (stamp : RegistrationGeneration name) where
  constructor MkL3R32LocatedGeneratedBirth
  birthParent : name
  birthComponent : Component key value world error
  birthOccurrence : LocatedActionOccurrence
    (OInsert selected (ChildOf birthParent) birthComponent) trace
  0 birthStampExact : stamp =
    MkRegistrationGeneration selected (locatedActionOrdinal birthOccurrence)
