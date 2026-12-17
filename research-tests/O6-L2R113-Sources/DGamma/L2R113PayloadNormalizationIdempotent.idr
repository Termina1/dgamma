module DGamma.L2R113PayloadNormalizationIdempotent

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
import DGamma.L2R113SamePayloadHalt
import DGamma.L2R113TerminalRerunKeepsHalt

%default total
%unbound_implicits off

||| Normalize again at the actual first result under the same settings.
||| The exact input stays fixed, successes are zero, and both halts are
||| either absent with no trial, or refusals of the same literal request.
export
0 payloadNormalizationIdempotent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {initial : SystemState name key value world error} ->
  (source : NativeInput initialName initialKey initial) ->
  (same : DPair.fst (normalizeVerifiedPayload ne ke owner child (DPair.fst (normalizeVerifiedPayload ne ke owner child source))) =
      DPair.fst (normalizeVerifiedPayload ne ke owner child source) **
    (DPair.fst (DPair.snd (normalizeVerifiedPayload ne ke owner child (DPair.fst (normalizeVerifiedPayload ne ke owner child source)))) = Z,
      SamePayloadHalt (terminalHalt (normalizeWithNativePath ne ke owner child source))
        (replace {p = \at => PayloadHalt ne ke owner child at} same
          (terminalHalt (normalizeWithNativePath ne ke owner child (DPair.fst (normalizeVerifiedPayload ne ke owner child source)))))))
payloadNormalizationIdempotent ne ke owner child source =
  terminalRerunKeepsHalt ne ke owner child (DPair.fst (normalizeVerifiedPayload ne ke owner child source))
    (terminalExclusion (normalizeWithNativePath ne ke owner child source))
    (terminalHalt (normalizeWithNativePath ne ke owner child source))
