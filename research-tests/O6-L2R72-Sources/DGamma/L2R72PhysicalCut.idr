module DGamma.L2R72PhysicalCut

import Data.Nat
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Executable cut with its actual state, the two halves of the input tape,
||| and a production availability witness on the very same right half.
||| No equality between independently computed states is needed.
public export
record PhysicalCut {name, key, world, error : Type} {value : key -> Type}
  {first, last : SystemState name key value world error}
  (run : Transitions first last) (ordinal : Nat) where
  constructor MkPhysicalCut
  cutState : SystemState name key value world error
  cutPrefix : Transitions first cutState
  cutSuffix : Transitions cutState last
  cutTrail : DGamma.CP3.AvailabilityTrace name key world error value cutSuffix
  0 cutSplit : appendTransitions cutPrefix cutSuffix = run
  0 cutCount : transitionCount cutPrefix = ordinal
