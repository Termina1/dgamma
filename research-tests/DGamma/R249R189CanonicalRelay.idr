module DGamma.R249R189CanonicalRelay

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R249ClosingFreeDone
import DGamma.R249FixedOrderAlreadySorted
import DGamma.R249NativeCanonicalDone
import DGamma.R249R189CapitalsForStep

%default total
%unbound_implicits off

||| Genuine opposite leg for the canonical span: the native Step's checked
||| endpoint relation has exactly the two produced canonical final indices.
||| It is not a literal equality of states or an assumed endpoint alignment.
public export
0 r249R189CanonicalRelay :
  {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle} ->
  (step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety) ->
  RelationalReplayEndpoint Nat R45Key Unit String R45Value r45NameEq r45KeyEq
    (canonicalFinal (canonicalSchedule (fst (r249R189CapitalsForStep step))))
    (canonicalFinal (canonicalSchedule (snd (r249R189CapitalsForStep step))))
r249R189CanonicalRelay step = blockSwapEndpoint step
