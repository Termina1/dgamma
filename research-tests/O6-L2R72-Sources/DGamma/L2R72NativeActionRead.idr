module DGamma.L2R72NativeActionRead

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Runtime action at a physical ordinal, with the exact native
||| source, target and surrounding tapes carried by its occurrence.
public export
record NativeActionRead {name, key, world, error : Type} {value : key -> Type}
  {first, last : SystemState name key value world error} (run : Transitions first last) (slot : Nat) where
  constructor MkNativeActionRead
  readLabel : Action name key value world error
  readOccurrence : LocatedActionOccurrence readLabel run
  0 readOrdinal : locatedActionOrdinal readOccurrence = slot
