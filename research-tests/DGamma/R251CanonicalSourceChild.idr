module DGamma.R251CanonicalSourceChild

import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.R249ClosingFreeDone
import DGamma.R249FixedOrderAlreadySorted
import DGamma.R249IdentityCanonicalEndpoint
import DGamma.R250CanonicalBirthGivenBlocks
import DGamma.R250ChildSupport
import DGamma.R250CommonPrefix
import DGamma.R250MovedSuffix
import DGamma.R250NativeCuts
import DGamma.R250NativeDoneWithBirths
import DGamma.R250NativeEdges
import DGamma.R250NativeLinearizes
import DGamma.R250NativePairedOrigins
import DGamma.R250PairedBirth
import DGamma.R250PairedBridgeGivenBlocks
import DGamma.R250PairedCapitalGivenBlocks
import DGamma.R250PairedInputs
import DGamma.R250PairedNoClosing
import DGamma.R250PairedPlacement
import DGamma.R250PairedReductions
import DGamma.R250PairedTape
import DGamma.R250RightFirstCuts
import DGamma.R250SourceChildBirth
import DGamma.R250SourceTrace
import DGamma.R250SupportedFourthGivenBlocks
import DGamma.R251NativeBlocks
import DGamma.R251NativeCapital
import DGamma.R251NativeSupportedFourth
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Supply the actual source-canonical birth to forward occurrence replay.
||| Its canonical origin fold still reads the original literal 3@4.
public export
0 r251CanonicalSourceChild :
  (birth : LocatedGeneratedRegistration 3 0 r45Child (canonicalTrace (canonicalSchedule (r251NativeCapital False))) **
    registrationGeneration (replayGeneratedRegistrationOrigin
      (canonicalOccurrenceCorrespondence (r251NativeCapital False)) birth) = MkRegistrationGeneration 3 4)
r251CanonicalSourceChild = r250CanonicalBirthGivenBlocks False (r251NativeBlocks False)
