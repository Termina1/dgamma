module DGamma.L2R113PathFromSlotFreeRun

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R112NativeInput
import DGamma.L2R112SlotFreeRun
import DGamma.L2R113NativePayloadPath
import DGamma.L2R113PathFromPayloadRun

%default total
%unbound_implicits off

||| Drop only the cursor bookkeeping. The number of successes and the
||| exact source and terminal inputs of the retained run do not change.
export
pathFromSlotFreeRun : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {0 initial : SystemState name key value world error} -> {0 source, terminal : NativeInput initialName initialKey initial} ->
  {0 successes : Nat} -> SlotFreeRun ne ke owner child source terminal successes ->
  NativePayloadPath ne ke owner child source terminal successes
pathFromSlotFreeRun (NoRawChild _) = NativePathDone
pathFromSlotFreeRun (FromRawChild j _ run _) = pathFromPayloadRun j run
