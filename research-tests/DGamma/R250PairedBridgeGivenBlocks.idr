module DGamma.R250PairedBridgeGivenBlocks

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O20AllNameSynchronizationSpike
import DGamma.CP5O20SupportedBridgeAssemblySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R249ClosingFreeDone
import DGamma.R249FixedOrderAlreadySorted
import DGamma.R249IdentityCanonicalEndpoint
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import DGamma.R250PairedInputs
import DGamma.R250PairedInputsA9
import DGamma.R250PairedUnique
import DGamma.R250NativePairedOrigins
import DGamma.R250NativeDoneWithBirths
import DGamma.R250PairedCapitalGivenBlocks
import DGamma.R250NativeEndCut
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the real supported-birth endpoint bridge under full native
||| window geometry for the two exact orders. The native occurrence map,
||| same inputs, A9, uniqueness and all-name cut are produced, not premises.
||| No operational selector, permutation certification or geometry proof
||| is asserted by this connector.
public export
0 r250PairedBridgeGivenBlocks :
  (leftBlocks : ActorBlockDecomposition Nat R45Key Unit String R45Value r45NameEq r45KeyEq [0,3,1,2]
    (r250PairedTape False)) ->
  (rightBlocks : ActorBlockDecomposition Nat R45Key Unit String R45Value r45NameEq r45KeyEq [0,3,2,1]
    (r250PairedTape True)) ->
  ReplayedCanonicalEndpointBridge Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (r250PairedTape False) (r250PairedTape True) (fst r250PairedInputs)
    (r250PairedCapitalGivenBlocks False leftBlocks) (r250PairedTape True) r250NativePairedOrigins
    (r250PairedCapitalGivenBlocks True rightBlocks)
r250PairedBridgeGivenBlocks leftBlocks rightBlocks =
  o20SupportedBridgeFromOwnedCut Nat R45Key Unit String R45Value r45NameEq r45KeyEq r45Protocol
    (r250PairedTape False) (r250PairedTape True) (fst r250PairedInputs)
    (r250PairedCapitalGivenBlocks False leftBlocks) (r250PairedCapitalGivenBlocks True rightBlocks)
    (r250PairedUnique False) (r250PairedUnique True) r250PairedInputsA9 (r250PairedTape True) r250NativePairedOrigins
    (replace {p = \rho => O20AllNameCut Nat R45Key Unit String R45Value r45NameEq rho (r250Cut 12) (r250Cut 12)}
      (sym (snd (snd r250PairedInputs))) r250NativeEndCut)
