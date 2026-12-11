module DGamma.R222SerialReplayR214

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5O19SurfaceSpike
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import DGamma.R220BATrajectory
import DGamma.R222SerialCheckedReplay
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Re-run the checked steps from the same existing source; no BA state,
||| trajectory or desired result is passed to the interpreter. Only the
||| already approved supported name map is reused from R220.
export
0 r222SerialR214Returned : Maybe (end : SystemState Nat ToyKey ToyValue ToyRuntime String **
  Transitions (r213PairCut 0) end)
r222SerialR214Returned = case macroReplaySelectedRequests
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  r213PairLeftBlock r213PairRightBlock (safetyBlocksOrdered r214bPairSafety)
  (safetyBlocksAdjacent r214bPairSafety) r220NameSwap of
    Nothing => Nothing
    Just (end ** (trace ** word)) => Just (end ** trace)
