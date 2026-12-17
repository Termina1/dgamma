module DGamma.R221PairReadBA

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R221PairReadLogic
import DGamma.R214PairRuntime
import DGamma.R213ProvisionIndependence
import DGamma.Core
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read each actual Fired cell of the BA trajectory. Only the two native
||| Finish cells require a registry lookup; both singleton reads compute.
export
0 r221BAActualReadSpine : R221PairReadSpine (licensedTrace (snd r220BAPlan))
r221BAActualReadSpine = R221ReadHead _ _ PairInsert
    (R221ReadHead _ _ PairInsert
    (R221ReadHead _ _ PairBegin
    (R221ReadHead _ _ PairInsert
    (R221ReadHead _ _ PairRetire
    (R221ReadHead _ _ (PairFinish Refl)
    (R221ReadHead _ _ PairRemove
    (R221ReadHead _ _ PairInsert
    (R221ReadHead _ _ PairRetire
    (R221ReadHead _ _ PairRemove
    (R221ReadHead _ _ PairBegin
    (R221ReadHead _ _ PairInsert
    (R221ReadHead _ _ PairRetire
    (R221ReadHead _ _ (PairFinish Refl)
    (R221ReadHead _ _ PairRemove
    (R221ReadHead _ _ PairInsert
    (R221ReadHead _ _ PairRetire
    (R221ReadHead _ _ PairRemove (R221ReadEnd))))))))))))))))))

||| Genuine Eq.54 trace independence of this BA trajectory, from its own
||| read spine, including iterator continuation and yielded inverse stability.
export
0 r221BAIndependent : TraceIndependent Nat ToyKey ToyRuntime String ToyValue (the (DecEq ToyKey) %search) (licensedTrace (snd r220BAPlan))
r221BAIndependent = r221PairIndependenceFromReads (the (DecEq ToyKey) %search) r221BAActualReadSpine
