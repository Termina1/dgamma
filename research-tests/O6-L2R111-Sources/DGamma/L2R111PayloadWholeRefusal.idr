module DGamma.L2R111PayloadWholeRefusal

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R108OldSlots
import DGamma.L2R108ChosenSpineRefusal
import DGamma.L2R109OriginalSuffixRefusal
import DGamma.L2R110OriginalScannerRefusal

%default total
%unbound_implicits off

||| Only the original scanner, packet and suffix refusals. The new
||| success constructor carries the facts needed for certification.
public export
PayloadWholeRefusal : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  (owner, child : name) -> {root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {k : Nat} ->
  PhysicalCut (beforeActionOccurrence birth) k ->
  (0 orig : DGamma.CP3.AvailabilityTrace name key world error value tape) -> Type
PayloadWholeRefusal ne ke owner child birth cut orig =
  Either (OriginalScannerRefusal ne ke orig (locatedActionOrdinal birth))
    (Either (ChosenSpineRefusal owner child oldSlots (cutSuffix cut)) (OriginalSuffixRefusal (afterActionOccurrence birth)))
