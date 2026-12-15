module DGamma.R253ReturnedActionClass

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253OriginalActionClass
import DGamma.R253TripleActionClass

%default total
%unbound_implicits off

||| Use a replay's actual located-origin map. No statement about retained
||| physical positions or ordering is needed for these label exclusions.
public export
0 r253ReturnedActionClass :
  {initial, final : SystemState Nat R45Key R45Value Unit String} -> {tape : Transitions initial final} ->
  ActionRegistrationReplayCorrespondence Nat R45Key Unit String R45Value r252TripleTape tape ->
  (label : Action Nat R45Key R45Value Unit String) -> LocatedActionOccurrence label tape -> R253TripleActionClass label
r253ReturnedActionClass origins label hit = atOrigin (replayActionOrigin origins hit)
  where
    0 atOrigin : (origin : LocatedActionOccurrence label r252TripleTape) -> R253TripleActionClass label
    atOrigin origin = r253OriginalActionClass (locatedActionOrdinal origin) label
      (rawClosingActionAtLocated Nat R45Key Unit String R45Value r252TripleTape label origin)
