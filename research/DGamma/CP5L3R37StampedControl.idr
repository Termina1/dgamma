module DGamma.CP5L3R37StampedControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ControlAction
import Decidable.Equality

%default total
%unbound_implicits off

||| Native non-root control, indexed by its exact original tape and stamped
||| at its source cut, not by an arbitrary birth of the same raw name.
public export
record L3R37StampedControl
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name)
  {0 initial, finalState : SystemState name key value world error}
  (0 trace : Transitions initial finalState) where
  constructor MkL3R37StampedControl
  0 controlActor : name
  0 controlRemoval : Bool
  0 controlOccurrence : LocatedActionOccurrence
    (l3r37ControlAction name key world error value controlRemoval controlActor) trace
  0 controlFiber : Fiber name key value world error
  0 controlParent : name
  0 controlFound : lookupFiber @{nameEq} controlActor
    (registry (actionBeforeState controlOccurrence)) = Just controlFiber
  0 controlParentExact : fiberParent controlFiber = ChildOf controlParent
  0 controlScanOrdinal : Nat
  0 controlLive : GenerationEnvironment name
  0 controlScan : GenerationTraceScan nameEq Z []
    (beforeActionOccurrence controlOccurrence) controlScanOrdinal controlLive
  0 controlCurrent : RegistrationGeneration name
  0 controlCurrentExact : lookupCurrentGeneration @{nameEq} controlActor controlLive = Just controlCurrent
