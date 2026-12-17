module DGamma.R248CrossedOwnerFourCutResidual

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
import DGamma.CP5O20AllNameSynchronizationSpike
import DGamma.CP5O20EpisodeSynchronizationSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.R221BABlockShape
import DGamma.R248RelatedInactiveStatus
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| The accepted R220 correspondence moves owner 4's Finish and Remove
||| from 5/6 to 13/14. For those aligned cuts, the foreign owner 0 is still
||| inactive on AB and already active on BA; all-name control lockstep is
||| impossible before Finish, before Remove and just after Remove. This
||| obstruction is only at these physical cuts, not at the endpoints.
public export
0 r248CrossedOwnerFourCutResidual :
  (Not (O20AllNameCut Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) r220NameSwap
    (fst (r221SplitNative 5 (licensedTrace r213PairPlan))) (fst (r221SplitNative 13 (licensedTrace (snd r220BAPlan))))),
   Not (O20AllNameCut Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) r220NameSwap
    (fst (r221SplitNative 6 (licensedTrace r213PairPlan))) (fst (r221SplitNative 14 (licensedTrace (snd r220BAPlan))))),
   Not (O20AllNameCut Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) r220NameSwap
    (fst (r221SplitNative 7 (licensedTrace r213PairPlan))) (fst (r221SplitNative 15 (licensedTrace (snd r220BAPlan))))))
r248CrossedOwnerFourCutResidual =
  (\paired => disagree (r248RelatedInactiveStatus (allNameControls paired 0)),
   \paired => disagree (r248RelatedInactiveStatus (allNameControls paired 0)),
   \paired => disagree (r248RelatedInactiveStatus (allNameControls paired 0)))
  where
    0 disagree : the (Maybe Bool) (Just True) = Just False -> Void
    disagree Refl impossible
