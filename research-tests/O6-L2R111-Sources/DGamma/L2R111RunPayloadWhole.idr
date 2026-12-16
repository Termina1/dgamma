module DGamma.L2R111RunPayloadWhole

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93PacketSlot
import DGamma.L2R104AppendAvailability
import DGamma.L2R108OldSlots
import DGamma.L2R108NativeDecisions
import DGamma.L2R108OldRequestWord
import DGamma.L2R108ChosenCellRefusal
import DGamma.L2R108ChosenSpineRefusal
import DGamma.L2R108ReachedCore
import DGamma.L2R111PayloadCore
import DGamma.L2R111RunPayloadCore
import DGamma.L2R109OriginalSuffixRefusal
import DGamma.L2R109OriginalSuffixGrammar
import DGamma.L2R109ReadOriginalSuffixGrammar
import DGamma.L2R109ReplayAfterCore
import DGamma.L2R109WholeRelocation
import DGamma.L2R109PrefixAvailability
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeExternal
import DGamma.L2R111PayloadWhole

%default total
%unbound_implicits off

||| One provenance-owning core, one recognition of the actual original
||| suffix, and one replay of each recognized edge at the reached state.
||| No post-success recognition or declaration observation.
export
runPayloadWhole : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  (owner, child : name) -> {root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  (prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} ->
  (0 initialValid : registryWellFormed @{initialName} @{initialKey} a = True) ->
  (0 unique : UniqueRawNameInsertions name key world error value initialName initialKey tape) ->
  Either (Either (ChosenSpineRefusal owner child oldSlots (cutSuffix cut)) (OriginalSuffixRefusal (afterActionOccurrence birth)))
    (PayloadWhole owner child root moving birth cut prior)
runPayloadWhole {name} {key} {world} {error} {value} owner child {root} {moving} birth cut prior {initialName} {initialKey} initialValid unique =
  case runPayloadCore owner child birth cut prior {initialName} {initialKey} initialValid unique of
    Left firstRefusal => Left (Left firstRefusal)
    Right (ReachedPayloadCore core site empty) => case readOriginalSuffixGrammar (afterActionOccurrence birth) of
      Left suffixRefusal => Left (Right suffixRefusal)
      Right grammar => case replayAfterCore grammar core of
        MkReplayedSuffix destination replayed trail snapshot valid word count external => Right
          (ReachedPayloadWhole (ReachedWhole core (MkReplayedSuffix {old = afterActionOccurrence birth} {current = reachedState core}
              destination replayed trail snapshot valid word count external)
            (appendTransitions (cutPrefix cut) (appendTransitions (reachedCore core) replayed))
            (appendAvailability (cutPrefix cut) (appendTransitions (reachedCore core) replayed)
              (prefixAvailability (cutPrefix cut) (cutSuffix cut)
                (replace {p = \run => DGamma.CP3.AvailabilityTrace name key world error value run} (sym (cutSplit cut)) prior))
              (appendAvailability (reachedCore core) replayed (reachedTrail core) trail))
            Refl (wholeExternal owner child root moving birth cut core
              (MkReplayedSuffix {old = afterActionOccurrence birth} {current = reachedState core}
              destination replayed trail snapshot valid word count external)) snapshot) grammar site empty)
