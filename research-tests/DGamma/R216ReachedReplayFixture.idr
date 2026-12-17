module DGamma.R216ReachedReplayFixture

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5R216RightReleaseRanges
import DGamma.R23CorrectedInternalFixturePositive
import DGamma.R211ThreeActorCoreReplayPositive
import DGamma.R215StableFreeReplay
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the real [1,2,3] -> [2,1,3] whole passage, and re-scan exactly
||| the reached blocks (including the untouched third), not its source tags.
export
0 r216ReachedR211NativeClassification :
  (WholeBlockSwapDerivation Nat R23Key Unit Unit R23Value r23Protocol r23NameEq r23KeyEq
    r211Swap r211Trace r211Decomposition r211Bundle r211Safety (blockSwapTrace r211Operational),
   (actor : Nat) -> (member : Elem actor [2,1,3]) ->
   Either (NoRootOrchestration r23NameEq (blockBody (decomposedBlock (blockSwapBlocks r211Operational) actor member)))
     (action : Action Nat R23Key R23Value Unit Unit **
       StableFirstRoot Nat R23Key Unit Unit R23Value r23NameEq (blockBody (decomposedBlock (blockSwapBlocks r211Operational) actor member)) action))
r216ReachedR211NativeClassification =
  (blockSwapWholeDerivation r211Operational,
   \actor, member => classifyReachedNativeBlock (decomposedBlock (blockSwapBlocks r211Operational) actor member))
