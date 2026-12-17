module DGamma.R250SupportedFourthGivenBlocks

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.Metatheory
import DGamma.R249ClosingFreeDone
import DGamma.R249FixedOrderAlreadySorted
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250RightFirstCuts
import DGamma.R250MovedSuffix
import DGamma.R250SourceTrace
import DGamma.R250SourceChildBirth
import DGamma.R250PairedTape
import DGamma.R250PairedBirth
import DGamma.R250PairedInputs
import DGamma.R250NativePairedOrigins
import DGamma.R250PairedCapitalGivenBlocks
import DGamma.R250NativeDoneWithBirths
import DGamma.R250PairedBridgeGivenBlocks
import DGamma.R250ChildSupport
import Data.Fin
import Data.List
import Data.Nat
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Apply the supported-generated fourth clause to the genuine nonempty
||| right-native Child3 birth. Only the exact native window geometries
||| remain premises; the positive support and both origin maps are real.
public export
0 r250SupportedFourthGivenBlocks :
  (leftBlocks : ActorBlockDecomposition Nat R45Key Unit String R45Value r45NameEq r45KeyEq [0,3,1,2]
    (r250PairedTape False)) ->
  (rightBlocks : ActorBlockDecomposition Nat R45Key Unit String R45Value r45NameEq r45KeyEq [0,3,2,1]
    (r250PairedTape True)) ->
  (sourceBirth : LocatedGeneratedRegistration 3 0 r45Child
    (canonicalTrace (canonicalSchedule (r250PairedCapitalGivenBlocks False leftBlocks))) **
    (sourceBirth = replayGeneratedRegistrationOrigin r250NativePairedOrigins (fst (r250PairedBirth True)),
     (targetBirth : LocatedGeneratedRegistration
        (renameForward (expectedBridgeBijection (fst r250PairedInputs)) 3)
        (renameForward (expectedBridgeBijection (fst r250PairedInputs)) 0) r45Child
        (canonicalTrace (canonicalSchedule (r250PairedCapitalGivenBlocks True rightBlocks))) **
      generationForward (generatedGenerationBijection (fst r250PairedInputs))
        (registrationGeneration (replayGeneratedRegistrationOrigin
          (canonicalOccurrenceCorrespondence (r250PairedCapitalGivenBlocks False leftBlocks)) sourceBirth)) =
      registrationGeneration (replayGeneratedRegistrationOrigin
        (canonicalOccurrenceCorrespondence (r250PairedCapitalGivenBlocks True rightBlocks)) targetBirth))))
r250SupportedFourthGivenBlocks leftBlocks rightBlocks =
  replayedGeneratedBirthMatched (r250PairedBridgeGivenBlocks leftBlocks rightBlocks)
    (fst (r250PairedBirth True)) (snd (snd r250ChildSupport))
