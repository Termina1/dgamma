module DGamma.L2R110RunCertifiedWholeRelocation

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
import DGamma.L2R93PacketSlot
import DGamma.L2R108OldSlots
import DGamma.L2R108ChosenCellRefusal
import DGamma.L2R108ChosenSpineRefusal
import DGamma.L2R108ReachedCore
import DGamma.L2R109OldRootOrdinal
import DGamma.L2R109OriginalSuffixGrammar
import DGamma.L2R109OriginalSuffixRefusal
import DGamma.L2R109ReadOriginalSuffixGrammar
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109RunWholeRelocation
import DGamma.L2R109TransportUnique
import DGamma.L2R109WholeRelocation
import DGamma.L2R110ReadDeclarations
import DGamma.L2R110OriginalScannerRefusal
import DGamma.L2R110ScreenOriginalScans
import DGamma.L2R110OriginalQuietExtension
import DGamma.L2R110ReachedQuietExtension
import DGamma.L2R110RankedWholeScans
import DGamma.L2R110CertifyWholeScans
import DGamma.L2R110WholeScanRefusal
import DGamma.L2R110CertifiedWholeRelocation

%default total
%unbound_implicits off

||| Screen the original, run R109 at most once, then certify precisely its
||| reached tape. The post-success grammar observation is syntax only;
||| neither it nor the declaration read replays a native action.
export
runCertifiedWholeRelocation : {name, key, world, error : Type} -> {value : key -> Type} ->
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
  Either (WholeScanRefusal ne ke owner child birth cut beforeBirth orig)
    (CertifiedWholeRelocation ne ke initialName initialKey owner child root moving birth cut beforeBirth orig)
runCertifiedWholeRelocation {name} {key} {world} {error} {value} ne ke owner child {root} {moving}
    birth {k} cut beforeBirth orig {initialName} {initialKey} initialValid unique =
  case screenOriginalScans ne ke birth orig of
    Left sourceRefusal => Left (Left sourceRefusal)
    Right (Element () source) =>
      case runWholeRelocation owner child birth cut beforeBirth {initialName} {initialKey} initialValid unique of
        Left nativeRefusal => Left (Right (Left nativeRefusal))
        Right run => case readOriginalSuffixGrammar (afterActionOccurrence birth) of
          Left syntaxRefusal => Left (Right (Right (run ** Left syntaxRefusal)))
          Right grammar => case readDeclarations (selectedChild (movedCore run)) of
            Left declarations => Left (Right (Right (run ** Right declarations)))
            Right (Element () empty) => Right (finish run grammar empty (fst source) (snd source)
              (phaseScanOk ne ke (researchTrail (wholeAvailability run))) Refl)
  where
    finish : (run : WholeRelocation owner child root moving birth cut beforeBirth) ->
      (0 grammar : OriginalSuffixGrammar (afterActionOccurrence birth)) ->
      (0 empty : dependencies (componentProvisions (selectedChild (movedCore run))) = []) ->
      (0 forced : ForcedOnTrace ne ke (researchTrail orig) (locatedActionOrdinal birth)) ->
      (0 phase : phaseScanOk ne ke (researchTrail orig) = True) ->
      (seen : Bool) -> (0 read : phaseScanOk ne ke (researchTrail (wholeAvailability run)) = seen) ->
      CertifiedWholeRelocation ne ke initialName initialKey owner child root moving birth cut beforeBirth orig
    finish run grammar empty forced phase seen read = ReachedCertifiedWhole run grammar empty
      (transportUnique birth cut run unique) checked seen read (trans (sym read) (reachedPhase checked))
      where
        0 checked : RankedWholeScans ne ke (nativeTrailOfChain (cutPrefix cut)) (researchTrail orig)
          (researchTrail (wholeAvailability run)) root moving k
        checked = certifyWholeScans ne ke birth cut run orig
          (originalQuietExtension ne ke birth cut run grammar) (reachedQuietExtension ne ke birth cut run grammar empty)
          (replace {p = ForcedOnTrace ne ke (researchTrail orig)} (oldRootOrdinal birth cut run) forced) phase
