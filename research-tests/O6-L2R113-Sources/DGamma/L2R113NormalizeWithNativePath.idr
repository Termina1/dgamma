module DGamma.L2R113NormalizeWithNativePath

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112RequestPayload
import DGamma.L2R112NoFurtherPayload
import DGamma.L2R112PayloadObservations
import DGamma.L2R112SlotFreeRun
import DGamma.L2R112NativeInput
import DGamma.L2R112NormalizeVerifiedPayload
import DGamma.L2R113RetainedNativePath
import DGamma.L2R113RetainVerifiedPath

%default total
%unbound_implicits off

||| Executable path and stop readback from one verified R112 evaluation.
||| The duplicated calls in the result indices are erased.
export
normalizeWithNativePath : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {initial : SystemState name key value world error} ->
  (source : NativeInput initialName initialKey initial) ->
  RetainedNativePath ne ke owner child source (DPair.fst (normalizeVerifiedPayload ne ke owner child source))
    (DPair.fst (DPair.snd (normalizeVerifiedPayload ne ke owner child source)))
normalizeWithNativePath ne ke owner child source = retainVerifiedPath (normalizeVerifiedPayload ne ke owner child source)
