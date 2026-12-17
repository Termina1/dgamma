module DGamma.L2R103FiveBeforeBirth

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R103RootBirthAt

%default total
%unbound_implicits off

||| The observed physical cut in the exact pre-birth tape. Its right half
||| is five edges wide, and no other physical ordinal has that geometry.
public export
record FiveBeforeBirth {name, key, world, error : Type} {value : key -> Type}
  {first, last : SystemState name key value world error} {run : Transitions first last} {slot : Nat}
  (hit : RootBirthAt run slot) where
  constructor MkFiveBeforeBirth
  predecessorOrdinal : Nat
  observedCut : PhysicalCut (beforeActionOccurrence (rootOccurrence hit)) predecessorOrdinal
  0 ordinalDistance : predecessorOrdinal + 5 = locatedActionOrdinal (rootOccurrence hit)
  0 actualWidth : transitionCount (cutSuffix observedCut) = 5
  0 uniquePredecessor : (other : Nat) ->
    other + 5 = locatedActionOrdinal (rootOccurrence hit) -> other = predecessorOrdinal
