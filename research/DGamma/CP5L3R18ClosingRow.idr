module DGamma.CP5L3R18ClosingRow

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the current discarded stamp qualifies: an old discarded birth
||| at a reused raw name grants no exception. The tree and final lookup are
||| supplied by the consumer of this single-sided witness.
public export
record L3R18ClosingRow
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (current : GenerationEnvironment name)
  (discarded : List (RegistrationGeneration name))
  (end : SystemState name key value world error) (actor : name) where
  constructor MkL3R18ClosingRow
  0 ordinal : Nat
  0 currentStamp : lookupCurrentGeneration @{nameEq} actor current =
    Just (MkRegistrationGeneration actor ordinal)
  0 discardedStamp : Elem (MkRegistrationGeneration actor ordinal) discarded
  0 parent : name
  0 cell : Fiber name key value world error
  0 present : lookupFiber @{nameEq} actor (registry end) = Just cell
  0 generated : fiberParent cell = ChildOf parent
