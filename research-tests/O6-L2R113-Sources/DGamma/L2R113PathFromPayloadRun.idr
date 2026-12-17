module DGamma.L2R113PathFromPayloadRun

import Decidable.Equality
import DGamma.Calculus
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
import DGamma.L2R112PayloadRun
import DGamma.L2R112LiteralPayloadStep
import DGamma.L2R113NativePayloadPath

%default total
%unbound_implicits off

||| Take exactly the stored successful requests. The stored refusal is
||| not a success or a self-loop, and no evaluator is called here.
export
pathFromPayloadRun : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {0 initial : SystemState name key value world error} -> {0 source, terminal : NativeInput initialName initialKey initial} ->
  {0 endChild, successes : Nat} -> (j : Nat) -> PayloadRun ne ke owner child source j terminal endChild successes ->
  NativePayloadPath ne ke owner child source terminal successes
pathFromPayloadRun _ (PayloadStopped _ _ _ _) = NativePathDone
pathFromPayloadRun {source} j (PayloadAdvanced _ hit five success literal rest) =
  NativePathNext (j + 5) (LiteralPayloadMove {source} hit five success literal) (pathFromPayloadRun (S j) rest)
