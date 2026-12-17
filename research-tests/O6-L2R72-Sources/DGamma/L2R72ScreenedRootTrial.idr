module DGamma.L2R72ScreenedRootTrial

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R72RootInsertTrial

%default total
%unbound_implicits off

||| Trial tied to a strict earlier cut of the exact old birth prefix.
||| Screen positivity does not determine the independently checked trial.
public export
record ScreenedRootTrial {name, key, world, error : Type} {value : key -> Type}
  {first, last : SystemState name key value world error} {run : Transitions first last}
  (ne : DecEq name) (ke : DecEq key) (root : name) (comp : Component key value world error)
  (birth : LocatedActionOccurrence (OInsert root Root comp) run)
  (trail : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth))
  (ordinal : Nat) where
  constructor MkScreenedRootTrial
  physicalCut : PhysicalCut (beforeActionOccurrence birth) ordinal
  0 strictlyEarlier : LT ordinal (locatedActionOrdinal birth)
  0 screenAccepted : DGamma.CP3.rootCutCompatible name key world error value ne ke comp ordinal trail = True
  nativeTrial : RootInsertTrial ne ke root comp (cutState physicalCut)
