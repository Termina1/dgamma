module DGamma.L2R113RetainedNativePath

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R112NativeInput
import DGamma.L2R112NoFurtherPayload
import DGamma.L2R112PayloadObservations
import DGamma.L2R112SlotFreeRun
import DGamma.L2R113NativePayloadPath
import DGamma.L2R113PayloadHalt

%default total
%unbound_implicits off

||| Native path readback alongside the R112 itinerary and its soundness.
||| In particular the phase field still requires a positive success count.
public export
record RetainedNativePath {0 name, key, world, error : Type} {0 value : key -> Type}
    {0 initialName : DecEq name} {0 initialKey : DecEq key} {0 initial : SystemState name key value world error}
    (0 ne : DecEq name) (0 ke : DecEq key) (0 owner, child : name)
    (0 source, terminal : NativeInput initialName initialKey initial) (0 successes : Nat) where
  constructor RetainedPath
  originalRun : SlotFreeRun ne ke owner child source terminal successes
  successfulPath : NativePayloadPath ne ke owner child source terminal successes
  terminalHalt : PayloadHalt ne ke owner child terminal
  0 retainedObservations : PayloadObservations ne ke source terminal successes
  0 terminalRegistryValid : registryWellFormed @{ne} @{ke} (destination terminal) = True
  0 terminalExclusion : NoFurtherPayload ne ke owner child terminal
