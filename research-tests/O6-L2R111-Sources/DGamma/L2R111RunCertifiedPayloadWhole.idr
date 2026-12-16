module DGamma.L2R111RunCertifiedPayloadWhole

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R3ForcedClosure
import DGamma.L2R6ForcedScan
import DGamma.L2R10PhaseScan
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ResearchTrail
import DGamma.L2R93PacketSlot
import DGamma.L2R108OldSlots
import DGamma.L2R108ChosenSpineRefusal
import DGamma.L2R109OriginalSuffixRefusal
import DGamma.L2R110OriginalScannerRefusal
import DGamma.L2R110ScreenOriginalScans
import DGamma.L2R111PayloadWhole
import DGamma.L2R111RunPayloadWhole
import DGamma.L2R111PayloadWholeRefusal
import DGamma.L2R111CertifiedPayloadWhole
import DGamma.L2R111CertifyPayloadWhole

%default total
%unbound_implicits off

||| Screen the actual source, then run one provenance-owning whole move.
||| Every native success is certified directly, without a post-success
||| suffix or declaration check in this producer.
export
runCertifiedPayloadWhole : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  (owner, child : name) -> {root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  (beforeBirth : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)) ->
  (orig : DGamma.CP3.AvailabilityTrace name key world error value tape) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} ->
  (0 initialValid : registryWellFormed @{initialName} @{initialKey} a = True) ->
  (0 unique : UniqueRawNameInsertions name key world error value initialName initialKey tape) ->
  Either (PayloadWholeRefusal ne ke owner child birth cut orig)
    (CertifiedPayloadWhole ne ke initialName initialKey owner child root moving birth cut beforeBirth orig)
runCertifiedPayloadWhole ne ke owner child birth cut beforeBirth orig {initialName} {initialKey} initialValid unique =
  case screenOriginalScans ne ke birth orig of
    Left sourceRefusal => Left (Left sourceRefusal)
    Right (Element () source) =>
      case runPayloadWhole owner child birth cut beforeBirth {initialName} {initialKey} initialValid unique of
        Left nativeRefusal => Left (Right nativeRefusal)
        Right run => Right (certifyPayloadWhole ne ke birth cut orig unique (fst source) (snd source) run)
