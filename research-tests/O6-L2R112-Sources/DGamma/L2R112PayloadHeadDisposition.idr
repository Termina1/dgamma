module DGamma.L2R112PayloadHeadDisposition

import Data.DPair
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R110CertifiedWholeRelocation
import DGamma.L2R111CertifiedPayloadWhole
import DGamma.L2R111DiscoverRequestedPayload
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112AdvanceNative
import DGamma.L2R112RequestPayload
import DGamma.L2R112NoFurtherPayload
import DGamma.L2R112PayloadTerminalExclusion
import DGamma.L2R112PayloadRun
import DGamma.L2R112SlotFreeRun
import DGamma.L2R112LiteralPayloadStep

%default total
%unbound_implicits off

||| The actual normalization either takes a first literal step or leaves
||| the exact input unchanged and already terminal. The witness comes
||| from the stored result, without asking R111 again.
export
0 payloadHeadDisposition : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> {0 source, terminal : NativeInput initialName initialKey initial} ->
  {0 successes : Nat} -> SlotFreeRun ne ke owner child source terminal successes ->
  Either (successes = Z, source = terminal, NoFurtherPayload ne ke owner child source)
    (LT 0 successes, (slot : Nat ** (next : NativeInput initialName initialKey initial **
      LiteralPayloadStep ne ke owner child source slot next)))
payloadHeadDisposition {source} stopped@(NoRawChild _) = Left (Refl, Refl, payloadTerminalExclusion source stopped)
payloadHeadDisposition {source} stopped@(FromRawChild _ _ (PayloadStopped _ _ _ _) _) =
  Left (Refl, Refl, payloadTerminalExclusion source stopped)
payloadHeadDisposition (FromRawChild j _ (PayloadAdvanced _ hit five success literal _) _) =
  Right (LTESucc LTEZero, (j + 5 ** (_ ** LiteralPayloadMove hit five success literal)))
