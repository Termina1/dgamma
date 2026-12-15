module DGamma.R249R189CapitalsForStep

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
import DGamma.R249NativeCanonicalDone
import DGamma.R249R189NoClosingPair
import DGamma.R249R189NoOriginalChildBirth
import DGamma.R249R189OrderingFromReplay
import DGamma.R249R189PlacementPair

%default total
%unbound_implicits off

||| Native originals already ordered at their respective valid fixed orders.
||| Construct both full capitals; the right begins at the real Step output
||| and uses its own blocks, replay premises, alignment, and parent controls.
public export
0 r249R189CapitalsForStep :
  {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle} ->
  (step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety) ->
  (IndependentCanonicalSchedule Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq (restoredIndependentTrace False),
   IndependentCanonicalSchedule Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq (blockSwapTrace step))
r249R189CapitalsForStep {swap} {safety} step =
  (r249NativeCanonicalDone r45Protocol r45NameEq r45KeyEq (restoredIndependentTrace False) restoredIndependentBundle
    (fst (r249R189NoClosingPair (OperationalActorStep swap ActorPermutationDone restoredIndependentDecomposition restoredIndependentBundle
      safety step (OperationalActorDone (blockSwapBlocks step) (blockSwapPremises step)))))
    (MkSupportOrderingCapital [0,1] (r249R189OrderingFromReplay False (restoredIndependentState 6)
      (replaySupportMatchesActive restoredIndependentBundle)
      (replayedControls (relationalReplayEndpointReflexiveSpike r45NameEq r45KeyEq (restoredIndependentState 6)
        (replayFinalWellFormed restoredIndependentBundle)))))
    restoredIndependentDecomposition (fst (r249R189PlacementPair step)) r249R189NoOriginalChildBirth,
   r249NativeCanonicalDone r45Protocol r45NameEq r45KeyEq (blockSwapTrace step) (blockSwapPremises step)
    (snd (r249R189NoClosingPair (OperationalActorStep swap ActorPermutationDone restoredIndependentDecomposition restoredIndependentBundle
      safety step (OperationalActorDone (blockSwapBlocks step) (blockSwapPremises step)))))
    (MkSupportOrderingCapital [1,0] (r249R189OrderingFromReplay True (blockSwapFinal step)
      (replaySupportMatchesActive (blockSwapPremises step)) (replayedControls (blockSwapEndpoint step))))
    (blockSwapBlocks step) (snd (r249R189PlacementPair step))
    (\birth => r249R189NoOriginalChildBirth (replayGeneratedRegistrationOrigin (blockSwapOccurrenceCorrespondence step) birth)))
