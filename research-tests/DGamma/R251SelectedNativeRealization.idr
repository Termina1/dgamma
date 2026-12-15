module DGamma.R251SelectedNativeRealization

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import DGamma.R251NativeBlocks
import DGamma.R251NativeReplayPremises
import DGamma.R251SelectedNativeLegacy
import Data.List

%default total
%unbound_implicits off

||| Use the selected step and then Done at exactly the step's own returned
||| trace, blocks, and replay bundle. No native-right tape is an argument.
public export
0 r251SelectedNativeRealization :
  (swap : AdjacentActorOrderSwap Nat [0,3,1,2] [0,3,2,1] **
    final : SystemState Nat R45Key R45Value Unit String **
    returned : Transitions (r250Cut 0) final **
    OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
      (ActorPermutationStep swap ActorPermutationDone) (r250PairedTape False)
      (r251NativeBlocks False) r251NativeReplayPremises returned)
r251SelectedNativeRealization = case fst r251SelectedNativeLegacy of
  (swap ** safety ** step) =>
    (swap ** blockSwapFinal step ** blockSwapTrace step **
      OperationalActorStep swap ActorPermutationDone (r251NativeBlocks False) r251NativeReplayPremises safety step
        (OperationalActorDone (blockSwapBlocks step) (blockSwapPremises step)))
