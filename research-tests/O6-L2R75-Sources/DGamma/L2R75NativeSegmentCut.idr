module DGamma.L2R75NativeSegmentCut

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement

%default total
%unbound_implicits off

||| The halves are of the very same tape at the requested physical count.
||| Both trails remain available so a later candidate can retain the real
||| prefix and separately re-execute only the proposed continuation.
public export
record NativeSegmentCut {name, key, world, error : Type} {value : key -> Type}
  {first, last : SystemState name key value world error} (run : Transitions first last) (offset : Nat) where
  constructor MkNativeSegmentCut
  segmentState : SystemState name key value world error
  segmentLeft : Transitions first segmentState
  segmentRight : Transitions segmentState last
  segmentLeftTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value segmentLeft
  segmentRightTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value segmentRight
  0 segmentExact : appendTransitions segmentLeft segmentRight = run
  0 segmentOffset : transitionCount segmentLeft = offset
