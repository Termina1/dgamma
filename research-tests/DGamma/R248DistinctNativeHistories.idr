module DGamma.R248DistinctNativeHistories

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R240SealedHead
import DGamma.R247ControlPhase
import DGamma.R248LiteralGenerationMap
import DGamma.CP5RawClosingRankSpike
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Distinctness of the entire dependent histories, despite the accepted
||| literal external inputs and the all-name endpoint cut. The first owner
||| Begin (physical coordinate 2) is a native counter-observation.
public export
0 r248DistinctNativeHistories :
  Not (the (end : SystemState Nat ToyKey ToyValue ToyRuntime String ** Transitions (r213PairCut 0) end)
    (r213PairCut 18 ** licensedTrace r213PairPlan) = (fst r220BAPlan ** licensedTrace (snd r220BAPlan)))
r248DistinctNativeHistories same = disagree (cong observe same)
  where
    0 observe : (end : SystemState Nat ToyKey ToyValue ToyRuntime String ** Transitions (r213PairCut 0) end) ->
      Maybe (Action Nat ToyKey ToyValue ToyRuntime String)
    observe (_ ** tape) = rawClosingActionAt Nat ToyKey ToyRuntime String ToyValue 2 tape

    0 disagree : the (Maybe (Action Nat ToyKey ToyValue ToyRuntime String)) (Just (LBegin 4)) = Just (LBegin 0) -> Void
    disagree Refl impossible
