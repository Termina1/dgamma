module DGamma.CP5L3R17PendingSlot

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Position of the pending head by its *whole remaining suffix* in the
||| parent's declared program. A tag or membership alone is not a slot.
public export
record L3R17PendingSlot
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name}
  {parent : name} {childComponent : Component key value world error}
  {source : SystemState name key value world error}
  (yielded : ParentRegistrationYield protocol nameEq parent childComponent source)
  (slot : Nat) where
  constructor MkL3R17PendingSlot
  consumed : List (StepEffect key value world error
    (dependencies (componentDependencies (fiberComponent (parentFiberAtYield yielded))))
    (componentProvisions (fiberComponent (parentFiberAtYield yielded))))
  0 exactSuffix : componentProgram (fiberComponent (parentFiberAtYield yielded)) =
    consumed ++ (sourceStep yielded :: sourceContinuation yielded)
  0 exactSlot : length consumed = slot
