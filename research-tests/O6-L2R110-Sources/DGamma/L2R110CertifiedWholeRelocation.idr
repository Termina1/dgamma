module DGamma.L2R110CertifiedWholeRelocation

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R10PhaseScan
import DGamma.L2R26WordBirth
import DGamma.L2R72PhysicalCut
import DGamma.L2R72ResearchTrail
import DGamma.L2R108ReachedCore
import DGamma.L2R109OriginalSuffixGrammar
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R110RankedWholeScans

%default total
%unbound_implicits off

||| One reached result owns both the executable tape and its availability.
||| Its external order and ordered snapshot are the R109 fields; all added
||| proofs read that same tape. No second reached tape is supplied.
public export
record CertifiedWholeRelocation {name, key, world, error : Type} {value : key -> Type}
    (ne : DecEq name) (ke : DecEq key) (0 initialName : DecEq name) (0 initialKey : DecEq key)
    {0 a, z : SystemState name key value world error} {0 tape : Transitions a z} {0 k : Nat}
    (owner, child, root : name) (moving : Component key value world error)
    (birth : LocatedActionOccurrence (OInsert root Root moving) tape)
    (cut : PhysicalCut (beforeActionOccurrence birth) k)
    (0 beforeBirth : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth))
    (0 orig : DGamma.CP3.AvailabilityTrace name key world error value tape) where
  constructor ReachedCertifiedWhole
  relocation : WholeRelocation owner child root moving birth cut beforeBirth
  0 originalGrammar : OriginalSuffixGrammar (afterActionOccurrence birth)
  0 reachedDeclarationsEmpty : dependencies (componentProvisions (selectedChild (movedCore relocation))) = []
  0 reachedInsertionsUnique : UniqueRawNameInsertions name key world error value initialName initialKey (wholeTape relocation)
  0 scannerRank : RankedWholeScans ne ke (nativeTrailOfChain (cutPrefix cut)) (researchTrail orig)
    (researchTrail (wholeAvailability relocation)) root moving k
  phaseReadback : Bool
  0 exactPhaseReadback : phaseScanOk ne ke (researchTrail (wholeAvailability relocation)) = phaseReadback
  0 phaseReadbackAccepted : phaseReadback = True
