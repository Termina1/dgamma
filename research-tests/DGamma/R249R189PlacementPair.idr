module DGamma.R249R189PlacementPair

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R249R189NoReachedLateInsert
import DGamma.R249R189NoSourceInsert
import DGamma.R249R189OriginalRows
import DGamma.R249R189RelatedRows
import DGamma.R249R189SelectedRootRead
import DGamma.R249R189SelfPlacement
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Produce both native placement proofs without scheduling a different
||| tape. The returned history uses its own actual root reads, no-late-
||| insertion proof, replay alignment and endpoint parent controls.
public export
0 r249R189PlacementPair :
  {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle} ->
  (step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety) ->
  (CanonicalInputPlacement Nat R45Key Unit String R45Value r45NameEq r45KeyEq (restoredIndependentState 6) [0,1]
    (restoredIndependentTrace False) (restoredIndependentTrace False),
   CanonicalInputPlacement Nat R45Key Unit String R45Value r45NameEq r45KeyEq (blockSwapFinal step) [1,0]
    (blockSwapTrace step) (blockSwapTrace step))
r249R189PlacementPair step =
  (r249R189SelfPlacement (restoredIndependentTrace False) (replayAligned restoredIndependentBundle) [0,1]
    Refl Refl (fst r249R189NoSourceInsert) (\actor, row, found => snd (fst r249R189OriginalRows actor row found)),
   r249R189SelfPlacement (blockSwapTrace step) (replayAligned (blockSwapPremises step)) [1,0]
    (r249R189SelectedRootRead step 0 r45Child Refl) (r249R189SelectedRootRead step 1 r45Child Refl)
    (r249R189NoReachedLateInsert step) (\actor, row, found => snd (r249R189RelatedRows (blockSwapFinal step)
      (replayedControls (blockSwapEndpoint step)) actor row found)))
