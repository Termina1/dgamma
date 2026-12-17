module DGamma.R248AcceptedHistoryCut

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
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.R248AcceptedEndpointCut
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

||| The authenticated accepted-input scan states fit the produced runtime
||| cut. Neither removed child nor removed forced root constrains its live
||| domain; their earlier births were checked by the separate native scans.
public export
0 r248AcceptedHistoryCut :
  O20HistoryCut Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
    (generatedGenerationBijection r248AcceptedDistinctInputs)
    (leftFinalGenerations (generatedRegistrationTree r248AcceptedDistinctInputs))
    (rightFinalGenerations (generatedRegistrationTree r248AcceptedDistinctInputs))
    (r213PairCut 18) (fst r220BAPlan)
r248AcceptedHistoryCut = MkO20HistoryCut identityNameBijection r248AcceptedEndpointCut reads reads
  where
    0 reads : (selected : Nat) -> (stamp : RegistrationGeneration Nat) ->
      lookupCurrentGeneration @{the (DecEq Nat) %search} selected
        [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1)] = Just stamp ->
      selected = generationName (generationForward r248LiteralGenerationMap stamp)
    reads Z stamp found = case justInjective found of Refl => Refl
    reads 1 stamp found = case found of Refl impossible
    reads 2 stamp found = case found of Refl impossible
    reads 3 stamp found = case found of Refl impossible
    reads 4 stamp found = case justInjective found of Refl => Refl
    reads (S (S (S (S (S more))))) stamp found = case found of Refl impossible
