module DGamma.R256ObservedTripleChild

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252FiniteBirthOrigin
import DGamma.R252RouteFinite
import DGamma.R252RouteOutput
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R255GeneratedAtRead
import DGamma.R255RawReadFromWord
import DGamma.R255SecondReturnLabelWord
import DGamma.R255TripleOriginalChild
import DGamma.R256TripleObservations
import Data.List

%default total
%unbound_implicits off

||| Follow Child3's source occurrence on the interpreter's actual finite path.
||| Use its own transported uniqueness and generation map at the final read.
public export
0 r256ObservedTripleChild :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape} ->
  (observations : R256TripleObservations premises unique) ->
  (birth : LocatedGeneratedRegistration 3 0 r45Child (routeTrace (observedOutput observations)) **
    (registrationOrdinal (replayGeneratedRegistrationOrigin
       (finiteDerivationOccurrenceCorrespondence (r252RouteFinite (observedOutput observations))) birth) = 4,
     registrationOrdinal birth = 4,
     generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence
       (r252RouteFinite (observedOutput observations)))) (MkRegistrationGeneration 3 4) = MkRegistrationGeneration 3 4))
r256ObservedTripleChild observations =
  case r252FiniteBirthOrigin (r252RouteFinite (observedOutput observations)) (fst r255TripleOriginalChild) of
    (birth ** (origin, stamp)) => (birth ** (trans origin (snd r255TripleOriginalChild), atTarget birth,
      trans (cong (generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence
        (r252RouteFinite (observedOutput observations))))) (sym (cong (MkRegistrationGeneration 3) (snd r255TripleOriginalChild))))
        (trans stamp (cong (MkRegistrationGeneration 3) (atTarget birth)))))
  where
    0 atTarget : (birth : LocatedGeneratedRegistration 3 0 r45Child (routeTrace (observedOutput observations))) ->
      registrationOrdinal birth = 4
    atTarget birth =
      case r255GeneratedAtRead (routeTrace (observedOutput observations)) 4 3 0 r45Child
             (trans (r255RawReadFromWord (routeTrace (observedOutput observations)) 4)
               (cong (\word => head' (drop 4 word)) (observedWord observations))) of
        (byRead ** positioned) => trans (uniqueInsertionPosition (routeUnique (observedOutput observations)) 3 (ChildOf 0) (ChildOf 0)
          r45Child r45Child (generatedRegistrationActionOccurrence birth) (generatedRegistrationActionOccurrence byRead)) positioned
