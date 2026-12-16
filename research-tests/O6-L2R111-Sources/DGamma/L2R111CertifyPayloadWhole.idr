module DGamma.L2R111CertifyPayloadWhole

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R3ForcedClosure
import DGamma.L2R6ForcedScan
import DGamma.L2R10PhaseScan
import DGamma.L2R26WordBirth
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ResearchTrail
import DGamma.L2R108EmptyPayload
import DGamma.L2R108ReachedCore
import DGamma.L2R109OldRootOrdinal
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109TransportUnique
import DGamma.L2R109WholeRelocation
import DGamma.L2R110OriginalQuietExtension
import DGamma.L2R110ReachedQuietExtension
import DGamma.L2R110RankedWholeScans
import DGamma.L2R110CertifyWholeScans
import DGamma.L2R110CertifiedWholeRelocation
import DGamma.L2R111PayloadWhole
import DGamma.L2R111CertifiedPayloadWhole

%default total
%unbound_implicits off

||| Use facts already held by this result. The reached phase is read on
||| the returned availability path but is not a guard or a possible refusal.
export
certifyPayloadWhole : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (orig : DGamma.CP3.AvailabilityTrace name key world error value tape) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} ->
  (0 unique : UniqueRawNameInsertions name key world error value initialName initialKey tape) ->
  (0 forced : ForcedOnTrace ne ke (researchTrail orig) (locatedActionOrdinal birth)) ->
  (0 phase : phaseScanOk ne ke (researchTrail orig) = True) ->
  PayloadWhole owner child root moving birth cut prior ->
  CertifiedPayloadWhole ne ke initialName initialKey owner child root moving birth cut prior orig
certifyPayloadWhole {name} {key} {world} {error} {value} ne ke {owner} {child} {root} {moving}
    birth {k} cut {prior} orig {initialName} {initialKey} unique forced phase (ReachedPayloadWhole run grammar site empty) =
  finish (phaseScanOk ne ke (researchTrail (wholeAvailability run))) Refl
  where
    0 checked : RankedWholeScans ne ke (nativeTrailOfChain (cutPrefix cut)) (researchTrail orig)
      (researchTrail (wholeAvailability run)) root moving k
    checked = certifyWholeScans ne ke birth cut run orig
      (originalQuietExtension ne ke birth cut run grammar)
      (reachedQuietExtension ne ke birth cut run grammar (noDeclarations empty))
      (replace {p = ForcedOnTrace ne ke (researchTrail orig)} (oldRootOrdinal birth cut run) forced) phase

    finish : (seen : Bool) -> (0 read : phaseScanOk ne ke (researchTrail (wholeAvailability run)) = seen) ->
      CertifiedPayloadWhole ne ke initialName initialKey owner child root moving birth cut prior orig
    finish seen read = ReachedCertifiedPayloadWhole
      (ReachedCertifiedWhole run grammar (noDeclarations empty) (transportUnique birth cut run unique)
        checked seen read (trans (sym read) (reachedPhase checked))) site empty
