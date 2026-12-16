module DGamma.L2R112NormalizeVerifiedPayload

import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R103RootBirthAt
import DGamma.L2R10PhaseScan
import DGamma.L2R111DiscoverRequestedPayload
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeEndpointValid
import DGamma.L2R112NativeInput
import DGamma.L2R112NoFurtherPayload
import DGamma.L2R112NormalizePayload
import DGamma.L2R112ObservePayloadRun
import DGamma.L2R112PayloadObservations
import DGamma.L2R112PayloadTerminalExclusion
import DGamma.L2R112RequestPayload
import DGamma.L2R112SlotFreeRun
import DGamma.L2R72ResearchTrail
import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Executable normalization with its native endpoint and actual first
||| refusal retained. The observations and terminal theorem are erased;
||| no statement assumes that a subsequent trial happened again.
export
normalizeVerifiedPayload : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {initial : SystemState name key value world error} ->
  (source : NativeInput initialName initialKey initial) -> (terminal : NativeInput initialName initialKey initial **
    (successes : Nat ** Subset (SlotFreeRun ne ke owner child source terminal successes)
      (\_ => (PayloadObservations ne ke source terminal successes,
        registryWellFormed @{ne} @{ke} (destination terminal) = True,
        NoFurtherPayload ne ke owner child terminal))))
normalizeVerifiedPayload ne ke owner child source = case normalizePayload ne ke owner child source of
  (terminal ** (steps ** run)) => (terminal ** (steps ** Element run
    (observePayloadRun run, nativeEndpointValid ne ke terminal, payloadTerminalExclusion terminal run)))
