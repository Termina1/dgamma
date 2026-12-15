module DGamma.R249R189CanonicalReadback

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
import DGamma.R249IdentityCanonicalEndpoint
import DGamma.R249NativeCanonicalDone
import DGamma.R249R189CapitalsForStep

%default total
%unbound_implicits off

||| Read back the fixed orders, *dependent* final-state/tape projections,
||| and both empty withdrawal domains of the actual produced capitals.
||| No equality between the two histories' final state indices is asserted.
public export
0 r249R189CanonicalReadback :
  {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle} ->
  (step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety) ->
  (supportOrder (canonicalSchedule (fst (r249R189CapitalsForStep step))) = [0,1],
   supportOrder (canonicalSchedule (snd (r249R189CapitalsForStep step))) = [1,0],
   the (end : SystemState Nat R45Key R45Value Unit String ** Transitions (restoredIndependentState 0) end)
      (canonicalFinal (canonicalSchedule (fst (r249R189CapitalsForStep step))) **
       canonicalTrace (canonicalSchedule (fst (r249R189CapitalsForStep step)))) =
      (restoredIndependentState 6 ** restoredIndependentTrace False),
   the (end : SystemState Nat R45Key R45Value Unit String ** Transitions (restoredIndependentState 0) end)
      (canonicalFinal (canonicalSchedule (snd (r249R189CapitalsForStep step))) **
       canonicalTrace (canonicalSchedule (snd (r249R189CapitalsForStep step)))) =
      (blockSwapFinal step ** blockSwapTrace step),
   endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule (fst (r249R189CapitalsForStep step)))) = [],
   endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule (snd (r249R189CapitalsForStep step)))) = [],
   endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule (fst (r249R189CapitalsForStep step)))) = [],
   endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule (snd (r249R189CapitalsForStep step)))) = [])
r249R189CanonicalReadback step = (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)
