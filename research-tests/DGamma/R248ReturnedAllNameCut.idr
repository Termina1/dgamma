module DGamma.R248ReturnedAllNameCut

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
import DGamma.R248ToyControlRead
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| All ordered projected tables and controls agree at the two real final
||| cuts under the already validated R220 current-name map. No order,
||| generated-tree or canonical-output claim is needed for this cut.
public export
0 r248ReturnedAllNameCut :
  O20AllNameCut Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) r220NameSwap
    (r213PairCut 18) (fst r220BAPlan)
r248ReturnedAllNameCut = MkO20AllNameCut (MkRenamedRuntimeEffects Refl tables) r220EndpointControls
  where
    0 tables : (selected : Nat) ->
      bindings (effectTables (projectEffectState {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String}
        @{the (DecEq Nat) %search} (r213PairCut 18)) selected) =
      bindings (effectTables (projectEffectState {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String}
        @{the (DecEq Nat) %search} (fst r220BAPlan)) (renameForward r220NameSwap selected))
    tables 0 = Refl
    tables 1 = Refl
    tables 2 = Refl
    tables 3 = Refl
    tables 4 = Refl
    tables 5 = Refl
    tables 6 = Refl
    tables (S (S (S (S (S (S (S n))))))) = Refl
