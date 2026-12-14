module DGamma.R248LiteralPreRemoveCut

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
import DGamma.CP5O20EndpointRebaseBoundarySpike
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| At the final literal external Remove, both owners finished and root 2
||| is still present on each tape. The two concrete pre-cuts compute to the
||| same state, hence agree on all names under the literal identity map.
||| This is not a cut under the R220 operational root-origin swap at slot 17.
public export
0 r248LiteralPreRemoveCut :
  O20AllNameCut Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) identityNameBijection
    (fst (r221SplitNative 17 (licensedTrace r213PairPlan))) (fst (r221SplitNative 17 (licensedTrace (snd r220BAPlan))))
r248LiteralPreRemoveCut = replace {p = O20AllNameCut Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) identityNameBijection (fst (r221SplitNative 17 (licensedTrace r213PairPlan)))}
  exact (o20IdentityAllNameCut (the (DecEq Nat) %search) (fst (r221SplitNative 17 (licensedTrace r213PairPlan))))
  where
    0 exact : fst (r221SplitNative 17 (licensedTrace r213PairPlan)) = fst (r221SplitNative 17 (licensedTrace (snd r220BAPlan)))
    exact = Refl
