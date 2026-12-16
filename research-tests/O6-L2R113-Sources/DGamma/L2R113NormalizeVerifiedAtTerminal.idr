module DGamma.L2R113NormalizeVerifiedAtTerminal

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
import DGamma.L2R113PathAgreesWithNormalization

%default total
%unbound_implicits off

||| Use a complete empty path to identify the actual R112 return on a
||| terminal input. Zero successful requests does not mean zero trials.
export
0 normalizeVerifiedAtTerminal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {initial : SystemState name key value world error} ->
  (input : NativeInput initialName initialKey initial) -> (0 terminal : NoFurtherPayload ne ke owner child input) ->
  (DPair.fst (normalizeVerifiedPayload ne ke owner child input) = input,
    DPair.fst (DPair.snd (normalizeVerifiedPayload ne ke owner child input)) = Z)
normalizeVerifiedAtTerminal ne ke owner child input terminal =
  case pathAgreesWithNormalization ne ke owner child input {terminal = input} NativePathDone terminal of
    (sameEnd, sameCount) => (sym sameEnd, sym sameCount)
