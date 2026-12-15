module DGamma.R251NativeSupportedFourth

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
import DGamma.R250SupportedFourthGivenBlocks
import DGamma.R251NativeBlocks
import DGamma.R251NativeCapital
import Data.Fin
import Data.List
import Data.Nat
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Close the R250 fourth-clause consumer at the genuine supported
||| native Child3 birth. Retain the returned dependent occurrences and
||| their mapped-generation equation, not an extra literal-stamp claim.
public export
0 r251NativeSupportedFourth :
  (sourceBirth : LocatedGeneratedRegistration 3 0 r45Child
    (canonicalTrace (canonicalSchedule (r251NativeCapital False))) **
    (sourceBirth = replayGeneratedRegistrationOrigin r250NativePairedOrigins (fst (r250PairedBirth True)),
     (targetBirth : LocatedGeneratedRegistration
        (renameForward (expectedBridgeBijection (fst r250PairedInputs)) 3)
        (renameForward (expectedBridgeBijection (fst r250PairedInputs)) 0) r45Child
        (canonicalTrace (canonicalSchedule (r251NativeCapital True))) **
      generationForward (generatedGenerationBijection (fst r250PairedInputs))
        (registrationGeneration (replayGeneratedRegistrationOrigin
          (canonicalOccurrenceCorrespondence (r251NativeCapital False)) sourceBirth)) =
      registrationGeneration (replayGeneratedRegistrationOrigin
        (canonicalOccurrenceCorrespondence (r251NativeCapital True)) targetBirth))))
r251NativeSupportedFourth = r250SupportedFourthGivenBlocks (r251NativeBlocks False) (r251NativeBlocks True)
