module DGamma.L2R113HaltFromSlotFreeRun

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R111DiscoverRequestedPayload
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R112NativeInput
import DGamma.L2R112RequestPayload
import DGamma.L2R112ReadTerminalRefusal
import DGamma.L2R112ChildSite
import DGamma.L2R112IsPayloadRefusal
import DGamma.L2R112SlotFreeRun
import DGamma.L2R113PayloadHalt

%default total
%unbound_implicits off

||| Report the stop already observed by R112, without a new scan or trial.
export
haltFromSlotFreeRun : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {0 initial : SystemState name key value world error} -> {0 source, terminal : NativeInput initialName initialKey initial} ->
  {0 successes : Nat} -> SlotFreeRun ne ke owner child source terminal successes -> PayloadHalt ne ke owner child terminal
haltFromSlotFreeRun (NoRawChild absent) = HaltWithoutTrial absent
haltFromSlotFreeRun {terminal} (FromRawChild _ j run _) = case readTerminalRefusal run of
  Element answer evidence => HaltAtRefusal {terminal} j (fst evidence) answer (fst (snd evidence)) (snd (snd evidence))
