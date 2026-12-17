module DGamma.L2R113TerminalRerunKeepsHalt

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
import DGamma.L2R113PayloadHalt
import DGamma.L2R113RetainedNativePath
import DGamma.L2R113NormalizeWithNativePath
import DGamma.L2R113NormalizeVerifiedAtTerminal
import DGamma.L2R113SamePayloadHalt
import DGamma.L2R113PayloadHaltsAgree

%default total
%unbound_implicits off

||| Besides zero successes, compare the actual new halt to the previous
||| halt after transporting along the equality of entire native inputs.
export
0 terminalRerunKeepsHalt : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {initial : SystemState name key value world error} ->
  (input : NativeInput initialName initialKey initial) -> (0 terminal : NoFurtherPayload ne ke owner child input) ->
  (0 before : PayloadHalt ne ke owner child input) ->
  (same : DPair.fst (normalizeVerifiedPayload ne ke owner child input) = input **
    (DPair.fst (DPair.snd (normalizeVerifiedPayload ne ke owner child input)) = Z,
      SamePayloadHalt before (replace {p = \at => PayloadHalt ne ke owner child at} same
        (terminalHalt (normalizeWithNativePath ne ke owner child input)))))
terminalRerunKeepsHalt ne ke owner child input terminal before =
  case normalizeVerifiedAtTerminal ne ke owner child input terminal of
    (same, zero) => (same ** (zero, payloadHaltsAgree {terminal = input} before
      (replace {p = \at => PayloadHalt ne ke owner child at} same (terminalHalt (normalizeWithNativePath ne ke owner child input)))))
