module DGamma.R248AcceptedDistinctInputs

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
import DGamma.R248CheckNoParentUnload
import DGamma.R248LiteralRegistrationTree
import DGamma.R248LiteralRootBirths
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Full accepted CP3 inputs for the distinct AB and returned BA histories.
||| Literal roots stay fixed, generated child birth coordinates move, and
||| both final live roots have exact bilateral generations. Native removals
||| do not supply a vestigial packet or an A9 control order.
public export
0 r248AcceptedDistinctInputs :
  SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (licensedTrace r213PairPlan) (licensedTrace (snd r220BAPlan))
r248AcceptedDistinctInputs = MkSameOrchestrationModuloGenerated r248LiteralGenerationMap r220LiteralSameInputs
  r248LiteralRootBirths r248LiteralRegistrationTree
  (MkCurrentEndpointRenaming identityNameBijection
    (\selected, fiber, found, root => Refl) (\selected, fiber, found, root => Refl)
    (\selected, stamp, found => Right (stamp ** (keep (generationForward r248LiteralGenerationMap) Refl Refl selected stamp found, found)))
    (\selected, stamp, found => Right (stamp ** (keep (generationBackward r248LiteralGenerationMap) Refl Refl selected stamp found, found))))
  where
    0 keep : (move : RegistrationGeneration Nat -> RegistrationGeneration Nat) ->
      move (MkRegistrationGeneration 0 1) = MkRegistrationGeneration 0 1 ->
      move (MkRegistrationGeneration 4 0) = MkRegistrationGeneration 4 0 ->
      (selected : Nat) -> (stamp : RegistrationGeneration Nat) ->
      lookupCurrentGeneration @{the (DecEq Nat) %search} selected
        [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1)] = Just stamp -> move stamp = stamp
    keep move zero four Z stamp found = case justInjective found of Refl => zero
    keep move zero four 1 stamp found = case found of Refl impossible
    keep move zero four 2 stamp found = case found of Refl impossible
    keep move zero four 3 stamp found = case found of Refl impossible
    keep move zero four 4 stamp found = case justInjective found of Refl => four
    keep move zero four (S (S (S (S (S more))))) stamp found = case found of Refl impossible
