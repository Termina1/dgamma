module DGamma.R251NativeReplayPremises

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R249ClosingFreeDone
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import DGamma.R250PairedReductions

%default total
%unbound_implicits off

||| Use the accepted native replay capital of the actual reached source.
public export
0 r251NativeReplayPremises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol
  r45NameEq r45KeyEq (r250PairedTape False)
r251NativeReplayPremises = chainReplayCapital (reducedPremises (r250PairedReductions False))
