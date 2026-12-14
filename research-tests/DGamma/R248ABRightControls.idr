module DGamma.R248ABRightControls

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

||| All four reached controls in the original second owner interval, by
||| native action/tag lookup and phase inversion on the original tape.
public export
0 r248ABRightControls :
  (R248ToyControlRead (licensedTrace r213PairPlan) 12 1 LocalRetire ORetireTag,
   R248ToyControlRead (licensedTrace r213PairPlan) 14 1 LocalRemove ORemoveTag,
   R248ToyControlRead (licensedTrace r213PairPlan) 16 2 LocalRetire ORetireTag,
   R248ToyControlRead (licensedTrace r213PairPlan) 17 2 LocalRemove ORemoveTag)
r248ABRightControls =
  (r248ToyControlAt (licensedTrace r213PairPlan) (licensedAlignment r213PairPlan)
     (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) 1 (ORetire 1) LocalRetire ORetireTag Refl,
   r248ToyControlAt (licensedTrace r213PairPlan) (licensedAlignment r213PairPlan)
     (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))) 1 (ORemove 1) LocalRemove ORemoveTag Refl,
   r248ToyControlAt (licensedTrace r213PairPlan) (licensedAlignment r213PairPlan)
     (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))) 2 (ORetire 2) LocalRetire ORetireTag Refl,
   r248ToyControlAt (licensedTrace r213PairPlan) (licensedAlignment r213PairPlan)
     (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))) 2 (ORemove 2) LocalRemove ORemoveTag Refl)
