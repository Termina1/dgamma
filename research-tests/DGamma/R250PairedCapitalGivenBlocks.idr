module DGamma.R250PairedCapitalGivenBlocks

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

%default total
%unbound_implicits off

||| The remaining input is full window geometry for this exact native
||| order and tape. Support, placement, reduction and nonempty accounting
||| come from the already checked native constructions.
public export
0 r250PairedCapitalGivenBlocks : (side : Bool) ->
  ActorBlockDecomposition Nat R45Key Unit String R45Value r45NameEq r45KeyEq
    (if side then [0,3,2,1] else [0,3,1,2]) (r250PairedTape side) ->
  IndependentCanonicalSchedule Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq (r250PairedTape side)
r250PairedCapitalGivenBlocks side blocks =
  r250NativeDoneWithBirths r45Protocol r45NameEq r45KeyEq (r250PairedTape side)
    (chainReplayCapital (reducedPremises (r250PairedReductions side))) (r250PairedNoClosing side)
    (MkSupportOrderingCapital (if side then [0,3,2,1] else [0,3,1,2]) (r250NativeLinearizes side)) blocks
    (r250PairedPlacement side (if side then [0,3,2,1] else [0,3,1,2]))
