module DGamma.L2R110WholeScanRefusal

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R108OldSlots
import DGamma.L2R108ChosenCellRefusal
import DGamma.L2R108ChosenSpineRefusal
import DGamma.L2R108ReachedCore
import DGamma.L2R109OriginalSuffixRefusal
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R110OriginalScannerRefusal

%default total
%unbound_implicits off

||| Three stages of refusal: original scanner; original R109 result;
||| or the two accepted observations on one exact R109 success. In the
||| last stage, retain the returned tape even when an observation refuses.
public export
WholeScanRefusal : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  (owner, child : name) -> {root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  (0 beforeBirth : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)) ->
  (0 orig : DGamma.CP3.AvailabilityTrace name key world error value tape) -> Type
WholeScanRefusal {key} ne ke owner child {root} {moving} birth cut beforeBirth orig =
  Either (OriginalScannerRefusal ne ke orig (locatedActionOrdinal birth))
    (Either (Either (ChosenSpineRefusal owner child oldSlots (cutSuffix cut)) (OriginalSuffixRefusal (afterActionOccurrence birth)))
      (run : WholeRelocation owner child root moving birth cut beforeBirth **
        Either (OriginalSuffixRefusal (afterActionOccurrence birth))
          (Subset (key, List key) (\keys => dependencies (componentProvisions (selectedChild (movedCore run))) = fst keys :: snd keys))))
