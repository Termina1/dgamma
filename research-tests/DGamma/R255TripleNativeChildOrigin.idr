module DGamma.R255TripleNativeChildOrigin

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R246OperationalFinite
import DGamma.R250NativeCuts
import DGamma.R252FiniteBirthOrigin
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253SecondSwap
import DGamma.R255GeneratedAtRead
import DGamma.R255RawReadFromWord
import DGamma.R255SecondReturnLabelWord
import DGamma.R255TripleNativeCertificate
import DGamma.R255TripleOriginalChild
import Data.List

%default total
%unbound_implicits off

||| Follow Child3's own source insertion through the composed native path.
||| Transported raw uniqueness identifies that witness with the target
||| read at 4; the generation equation uses the finite path's own map.
public export
0 r255TripleNativeChildOrigin :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape} ->
  (certificate : R255TripleNativeCertificate premises unique) ->
  (birth : LocatedGeneratedRegistration 3 0 r45Child (blockSwapTrace (secondReplay certificate)) **
    (registrationOrdinal (replayGeneratedRegistrationOrigin
       (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (realized certificate))) birth) = 4,
     registrationOrdinal birth = 4,
     generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence
       (r246OperationalFinite (realized certificate)))) (MkRegistrationGeneration 3 4) = MkRegistrationGeneration 3 4))
r255TripleNativeChildOrigin certificate =
  case r252FiniteBirthOrigin (r246OperationalFinite (realized certificate)) (fst r255TripleOriginalChild) of
    (birth ** (origin, stamp)) => (birth ** (trans origin (snd r255TripleOriginalChild), atTarget birth,
      trans (cong (generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence
        (r246OperationalFinite (realized certificate))))) (sym (cong (MkRegistrationGeneration 3) (snd r255TripleOriginalChild))))
        (trans stamp (cong (MkRegistrationGeneration 3) (atTarget birth)))))
  where
    0 atTarget : (birth : LocatedGeneratedRegistration 3 0 r45Child (blockSwapTrace (secondReplay certificate))) ->
      registrationOrdinal birth = 4
    atTarget birth =
      case r255GeneratedAtRead (blockSwapTrace (secondReplay certificate)) 4 3 0 r45Child
             (trans (r255RawReadFromWord (blockSwapTrace (secondReplay certificate)) 4)
               (cong (\word => head' (drop 4 word)) (targetWord certificate))) of
        (byRead ** positioned) => trans (uniqueInsertionPosition (targetUnique certificate) 3 (ChildOf 0) (ChildOf 0)
          r45Child r45Child (generatedRegistrationActionOccurrence birth) (generatedRegistrationActionOccurrence byRead)) positioned
