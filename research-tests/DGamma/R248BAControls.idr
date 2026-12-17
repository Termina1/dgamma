module DGamma.R248BAControls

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

||| All child and forced-root controls of the two independently inspected
||| BA ranges on the ACTUAL returned tape. The native phases and public
||| physical tag equations are derived separately for every reached cell.
public export
0 r248BAControls :
  (R248ToyControlRead (licensedTrace (snd r220BAPlan)) 4 1 LocalRetire ORetireTag,
   R248ToyControlRead (licensedTrace (snd r220BAPlan)) 6 1 LocalRemove ORemoveTag,
   R248ToyControlRead (licensedTrace (snd r220BAPlan)) 8 6 LocalRetire ORetireTag,
   R248ToyControlRead (licensedTrace (snd r220BAPlan)) 9 6 LocalRemove ORemoveTag,
   R248ToyControlRead (licensedTrace (snd r220BAPlan)) 12 5 LocalRetire ORetireTag,
   R248ToyControlRead (licensedTrace (snd r220BAPlan)) 14 5 LocalRemove ORemoveTag,
   R248ToyControlRead (licensedTrace (snd r220BAPlan)) 16 2 LocalRetire ORetireTag,
   R248ToyControlRead (licensedTrace (snd r220BAPlan)) 17 2 LocalRemove ORemoveTag)
r248BAControls =
  (r248ToyControlAt (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan))
     (FS (FS (FS (FS FZ)))) 1 (ORetire 1) LocalRetire ORetireTag Refl,
   r248ToyControlAt (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan))
     (FS (FS (FS (FS (FS (FS FZ)))))) 1 (ORemove 1) LocalRemove ORemoveTag Refl,
   r248ToyControlAt (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan))
     (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))) 6 (ORetire 6) LocalRetire ORetireTag Refl,
   r248ToyControlAt (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan))
     (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) 6 (ORemove 6) LocalRemove ORemoveTag Refl,
   r248ToyControlAt (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan))
     (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))) 5 (ORetire 5) LocalRetire ORetireTag Refl,
   r248ToyControlAt (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan))
     (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))) 5 (ORemove 5) LocalRemove ORemoveTag Refl,
   r248ToyControlAt (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan))
     (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))))) 2 (ORetire 2) LocalRetire ORetireTag Refl,
   r248ToyControlAt (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan))
     (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))))) 2 (ORemove 2) LocalRemove ORemoveTag Refl)
