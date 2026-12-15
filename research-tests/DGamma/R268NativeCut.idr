module DGamma.R268NativeCut

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| A measured cut of the given native tape, preserving both parts and
||| their shared state. Coordinates count edges before the cut.
public export
record R268NativeCut
  {name, key, world, error : Type} {value : key -> Type}
  {initial, final : SystemState name key value world error}
  (tape : Transitions initial final) (at : Nat) where
  constructor MkR268NativeCut
  cutState : SystemState name key value world error
  cutFront : Transitions initial cutState
  cutBack : Transitions cutState final
  0 cutWidth : transitionCount cutFront = at
  0 cutExact : appendTransitions cutFront cutBack = tape
