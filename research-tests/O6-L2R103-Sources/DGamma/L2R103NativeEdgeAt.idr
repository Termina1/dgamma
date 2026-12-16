module DGamma.L2R103NativeEdgeAt

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Actual edge at a physical ordinal, paired with the production trail
||| for its literal pre-edge tape (ending at the actual source state).
public export
record NativeEdgeAt {name, key, world, error : Type} {value : key -> Type}
  {first, last : SystemState name key value world error}
  (run : Transitions first last) (slot : Nat) where
  constructor MkNativeEdgeAt
  edgeLabel : Action name key value world error
  edgeOccurrence : LocatedActionOccurrence edgeLabel run
  preEdgeTrail : DGamma.CP3.AvailabilityTrace name key world error value
    (beforeActionOccurrence edgeOccurrence)
  0 edgeAtSlot : locatedActionOrdinal edgeOccurrence = slot
