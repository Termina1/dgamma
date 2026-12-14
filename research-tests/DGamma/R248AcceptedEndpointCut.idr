module DGamma.R248AcceptedEndpointCut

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
import DGamma.R248AcceptedDistinctInputs
import DGamma.R248LiteralRegistrationTree
import DGamma.R248LiteralGenerationMap
import DGamma.R248LiteralRootBirths
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| All-name cut under the actual accepted CP3 endpoint bijection, not the
||| different R220 operational-origin name map. The final state equality is
||| proved directly at both native histories' own endpoints; it does not
||| identify either endpoint with a canonical projection.
public export
0 r248AcceptedEndpointCut :
  O20AllNameCut Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
    (currentNameBijection (endpointRenaming r248AcceptedDistinctInputs)) (r213PairCut 18) (fst r220BAPlan)
r248AcceptedEndpointCut =
  replace {p = O20AllNameCut Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
    (currentNameBijection (endpointRenaming r248AcceptedDistinctInputs)) (r213PairCut 18)} sameLast
    (o20IdentityAllNameCut (the (DecEq Nat) %search) (r213PairCut 18))
  where
    0 sameLast : r213PairCut 18 = fst r220BAPlan
    sameLast = Refl
