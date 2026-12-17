module DGamma.L2R112PayloadTerminalExclusion

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R108ReachedCore
import DGamma.L2R109WholeRelocation
import DGamma.L2R110CertifiedWholeRelocation
import DGamma.L2R111CertifiedPayloadWhole
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112ChildSite
import DGamma.L2R112ReadTerminalRefusal
import DGamma.L2R112SlotFreeRun
import DGamma.L2R112NoFurtherPayload
import DGamma.L2R112ExcludeAtPayloadRefusal

%default total
%unbound_implicits off

||| The absent branch cannot have an original Child birth; the tested
||| branch uses its exact refusal, including runs with zero successes.
export
0 payloadTerminalExclusion : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> {0 source : NativeInput initialName initialKey initial} ->
  (terminal : NativeInput initialName initialKey initial) -> {0 successes : Nat} ->
  SlotFreeRun ne ke owner child source terminal successes -> NoFurtherPayload ne ke owner child terminal
payloadTerminalExclusion {owner} terminal (NoRawChild absent) = \_, _, success, _ =>
  absent (ChildOf owner) (selectedChild (movedCore (relocation (certificate (landed success))))) (originalSelectedChild success)
payloadTerminalExclusion terminal (FromRawChild _ endChild run _) =
  case readTerminalRefusal run of
    Element answer (site, refused, literal) => excludeAtPayloadRefusal terminal {j = endChild} site answer refused literal
