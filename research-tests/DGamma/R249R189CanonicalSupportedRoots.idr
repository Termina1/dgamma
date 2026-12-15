module DGamma.R249R189CanonicalSupportedRoots

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R249ClosingFreeDone
import DGamma.R249FixedOrderAlreadySorted
import DGamma.R249NativeCanonicalDone
import DGamma.R249R189CapitalsForStep
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Both literal roots are supported at both genuine canonical finals.
||| These witnesses come from the already justified native linearizations;
||| they do not purport to supply any generated supported child.
public export
0 r249R189CanonicalSupportedRoots :
  {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle} ->
  (step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety) ->
  (isSupported @{r45NameEq} @{r45KeyEq} 0 (canonicalFinal (canonicalSchedule (fst (r249R189CapitalsForStep step)))) = True,
   isSupported @{r45NameEq} @{r45KeyEq} 1 (canonicalFinal (canonicalSchedule (fst (r249R189CapitalsForStep step)))) = True,
   isSupported @{r45NameEq} @{r45KeyEq} 0 (canonicalFinal (canonicalSchedule (snd (r249R189CapitalsForStep step)))) = True,
   isSupported @{r45NameEq} @{r45KeyEq} 1 (canonicalFinal (canonicalSchedule (snd (r249R189CapitalsForStep step)))) = True)
r249R189CanonicalSupportedRoots step =
  (orderSound (orderedSupportLinearization (capitalOrdering (fst (r249R189CapitalsForStep step)))) 0 Here,
   orderSound (orderedSupportLinearization (capitalOrdering (fst (r249R189CapitalsForStep step)))) 1 (There Here),
   orderSound (orderedSupportLinearization (capitalOrdering (snd (r249R189CapitalsForStep step)))) 0 (There Here),
   orderSound (orderedSupportLinearization (capitalOrdering (snd (r249R189CapitalsForStep step)))) 1 Here)
