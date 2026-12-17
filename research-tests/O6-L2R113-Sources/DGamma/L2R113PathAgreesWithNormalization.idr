module DGamma.L2R113PathAgreesWithNormalization

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R111DiscoverRequestedPayload
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112RequestPayload
import DGamma.L2R112NoFurtherPayload
import DGamma.L2R112PayloadObservations
import DGamma.L2R112SlotFreeRun
import DGamma.L2R112NormalizeVerifiedPayload
import DGamma.L2R113NativePayloadPath
import DGamma.L2R113RetainedNativePath
import DGamma.L2R113NormalizeWithNativePath
import DGamma.L2R113NativeTerminalPathUnique

%default total
%unbound_implicits off

||| Compare any supplied complete literal path against the path read
||| from the actual R112 return, without substituting a snapshot endpoint.
export
0 pathAgreesWithNormalization : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {initial : SystemState name key value world error} ->
  (source : NativeInput initialName initialKey initial) -> {0 terminal : NativeInput initialName initialKey initial} ->
  {0 successes : Nat} -> (0 path : NativePayloadPath ne ke owner child source terminal successes) ->
  (0 stopped : NoFurtherPayload ne ke owner child terminal) ->
  (terminal = DPair.fst (normalizeVerifiedPayload ne ke owner child source),
    successes = DPair.fst (DPair.snd (normalizeVerifiedPayload ne ke owner child source)))
pathAgreesWithNormalization ne ke owner child source path stopped = compareRetained (normalizeWithNativePath ne ke owner child source)
  where
    0 compareRetained : {0 end : NativeInput initialName initialKey initial} -> {0 count : Nat} ->
      (0 actual : RetainedNativePath ne ke owner child source end count) -> (terminal = end, successes = count)
    compareRetained actual = nativeTerminalPathUnique path (successfulPath actual) stopped (terminalExclusion actual)
