module DGamma.R250CanonicalBirthGivenBlocks

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R249ClosingFreeDone
import DGamma.R249FixedOrderAlreadySorted
import DGamma.R249IdentityCanonicalEndpoint
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import DGamma.R250NativeLinearizes
import DGamma.R250PairedPlacement
import DGamma.R250PairedNoClosing
import DGamma.R250PairedReductions
import DGamma.R250NativeDoneWithBirths
import Data.List
import Decidable.Equality
import DGamma.R250PairedCapitalGivenBlocks
import DGamma.R250PairedBirth
import DGamma.R250ChildSupport

%default total
%unbound_implicits off

||| Under full native window geometry, the canonical occurrence map has
||| the real generated birth and preserves its original stamp. This uses
||| the actual canonical fold, not just the earlier reduction projection.
public export
0 r250CanonicalBirthGivenBlocks : (side : Bool) ->
  (blocks : ActorBlockDecomposition Nat R45Key Unit String R45Value r45NameEq r45KeyEq
    (if side then [0,3,2,1] else [0,3,1,2]) (r250PairedTape side)) ->
  (birth : LocatedGeneratedRegistration 3 0 r45Child
      (canonicalTrace (canonicalSchedule (r250PairedCapitalGivenBlocks side blocks))) **
    registrationGeneration (replayGeneratedRegistrationOrigin
      (canonicalOccurrenceCorrespondence (r250PairedCapitalGivenBlocks side blocks)) birth) = MkRegistrationGeneration 3 4)
r250CanonicalBirthGivenBlocks side blocks = (fst (r250PairedBirth side) ** snd (r250PairedBirth side))
