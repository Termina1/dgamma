module DGamma.L2R113RetainVerifiedPath

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R112NativeInput
import DGamma.L2R112NoFurtherPayload
import DGamma.L2R112PayloadObservations
import DGamma.L2R112SlotFreeRun
import DGamma.L2R113PathFromSlotFreeRun
import DGamma.L2R113HaltFromSlotFreeRun
import DGamma.L2R113RetainedNativePath

%default total
%unbound_implicits off

||| Consume the observed value of R112 verified normalization. The path
||| and halt are indexed by that value's own native input and count.
export
retainVerifiedPath : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> {0 source : NativeInput initialName initialKey initial} ->
  (observed : (terminal : NativeInput initialName initialKey initial **
    (successes : Nat ** Subset (SlotFreeRun ne ke owner child source terminal successes)
      (\_ => (PayloadObservations ne ke source terminal successes,
        registryWellFormed @{ne} @{ke} (destination terminal) = True,
        NoFurtherPayload ne ke owner child terminal))))) ->
  RetainedNativePath ne ke owner child source (DPair.fst observed) (DPair.fst (DPair.snd observed))
retainVerifiedPath (_ ** (_ ** Element run evidence)) =
  RetainedPath run (pathFromSlotFreeRun run) (haltFromSlotFreeRun run)
    (fst evidence) (fst (snd evidence)) (snd (snd evidence))
