module DGamma.R248ABLeftControls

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
import DGamma.R248ToyControlAt
import DGamma.R248ToyControlRead
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| All four reached controls in the original first owner interval, by
||| native action/tag lookup and phase inversion on the original tape.
public export
0 r248ABLeftControls :
  (R248ToyControlRead (licensedTrace r213PairPlan) 4 5 LocalRetire ORetireTag,
   R248ToyControlRead (licensedTrace r213PairPlan) 6 5 LocalRemove ORemoveTag,
   R248ToyControlRead (licensedTrace r213PairPlan) 8 6 LocalRetire ORetireTag,
   R248ToyControlRead (licensedTrace r213PairPlan) 9 6 LocalRemove ORemoveTag)
r248ABLeftControls =
  (r248ToyControlAt (licensedTrace r213PairPlan) (licensedAlignment r213PairPlan)
     (FS (FS (FS (FS FZ)))) 5 (ORetire 5) LocalRetire ORetireTag Refl,
   r248ToyControlAt (licensedTrace r213PairPlan) (licensedAlignment r213PairPlan)
     (FS (FS (FS (FS (FS (FS FZ)))))) 5 (ORemove 5) LocalRemove ORemoveTag Refl,
   r248ToyControlAt (licensedTrace r213PairPlan) (licensedAlignment r213PairPlan)
     (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))) 6 (ORetire 6) LocalRetire ORetireTag Refl,
   r248ToyControlAt (licensedTrace r213PairPlan) (licensedAlignment r213PairPlan)
     (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) 6 (ORemove 6) LocalRemove ORemoveTag Refl)
