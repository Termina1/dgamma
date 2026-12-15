module DGamma.R251SelectedNativeOutput

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import DGamma.R250PairedUnique
import DGamma.R251NativeBlocks
import DGamma.R251NativeLegacySelection
import DGamma.R251NativeReplayPremises
import DGamma.R251SelectedNativeLegacy
import Data.List
import Data.Maybe

%default total
%unbound_implicits off

||| Read the operational result's own trace-indexed geometry, replay
||| bundle and occurrence map, plus its proved source-to-return endpoint
||| relation. No transport to the independently executed right tape.
public export
0 r251SelectedNativeOutput :
  (final : SystemState Nat R45Key R45Value Unit String **
    returned : Transitions (r250Cut 0) final **
    (ActorBlockDecomposition Nat R45Key Unit String R45Value r45NameEq r45KeyEq [0,3,2,1] returned,
     ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq returned,
     RelationalReplayEndpoint Nat R45Key Unit String R45Value r45NameEq r45KeyEq (r250Cut 12) final,
     ActionRegistrationReplayCorrespondence Nat R45Key Unit String R45Value (r250PairedTape False) returned))
r251SelectedNativeOutput = case fst r251SelectedNativeLegacy of
  (_ ** _ ** step) => (blockSwapFinal step ** blockSwapTrace step **
    (blockSwapBlocks step, blockSwapPremises step, blockSwapEndpoint step, blockSwapOccurrenceCorrespondence step))
