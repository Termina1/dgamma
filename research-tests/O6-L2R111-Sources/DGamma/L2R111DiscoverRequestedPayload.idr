module DGamma.L2R111DiscoverRequestedPayload

import Data.DPair
import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R103NativeEdgeAt
import DGamma.L2R103IsRootInsert
import DGamma.L2R103RootBirthAt
import DGamma.L2R103ReadRootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R103LocateFiveBeforeBirth
import DGamma.L2R108OldSlots
import DGamma.L2R108ChosenCellRefusal
import DGamma.L2R108ChosenSpineRefusal
import DGamma.L2R109OriginalSuffixRefusal
import DGamma.L2R110OriginalScannerRefusal
import DGamma.L2R111PayloadWholeRefusal
import DGamma.L2R111CertifiedPayloadWhole
import DGamma.L2R111RunCertifiedPayloadWhole
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R111PackRequestedSuccess
import DGamma.L2R111RequestedPayloadResult

%default total
%unbound_implicits off

||| Look up one physical ordinal on the actual original tape and its
||| production availability. Try the provenance-owning producer once on
||| the unique width-five cut, if such a Root and pre-birth cut are present.
export
discoverRequestedPayload : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  {a, z : SystemState name key value world error} -> (original : Transitions a z) ->
  (orig : DGamma.CP3.AvailabilityTrace name key world error value original) -> (slot : Nat) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} ->
  (0 initialValid : registryWellFormed @{initialName} @{initialKey} a = True) ->
  (0 unique : UniqueRawNameInsertions name key world error value initialName initialKey original) ->
  RequestedPayloadResult ne ke initialName initialKey owner child orig slot
discoverRequestedPayload ne ke owner child original orig slot {initialName} {initialKey} initialValid unique =
  case readRootBirthAt original orig slot of
    Left (Left beyond) => RequestedOutside beyond
    Left (Right (Element other different)) => RequestedNotRoot other different
    Right hit => case locateFiveBeforeBirth hit of
      Left short => RequestedShort hit short
      Right five => case runCertifiedPayloadWhole ne ke owner child (rootOccurrence hit) (observedCut five)
          (preBirthTrail hit) orig {initialName} {initialKey} initialValid unique of
        Left refused => RequestedRefused hit five refused
        Right result => RequestedReached hit five (packRequestedSuccess hit five unique result)
