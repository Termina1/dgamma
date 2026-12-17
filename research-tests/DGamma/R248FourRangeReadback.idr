module DGamma.R248FourRangeReadback

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213ProvisionSource
import DGamma.R213TwoProvisionPlan
import DGamma.R247FindSharedProvision
import DGamma.R247FindNativeChildRelease
import DGamma.R247InspectRootControls
import DGamma.R247InspectOneRootBundle
import DGamma.R247InspectOwnerCore
import DGamma.R247InspectOutsideLifecycle
import DGamma.R247InspectInstalled
import DGamma.R247InspectLocatedBlock
import DGamma.R247InspectInlineAttachedOwner
import DGamma.R247R213InspectLeft
import DGamma.R248R213InspectRight
import DGamma.R220BATrajectory
import DGamma.R221BABlockShape
import DGamma.R248InspectNativeRange
import DGamma.R248AttachedRangeEvidence
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Reconstruct the four ranges on their own tapes. Root 6 and root 2
||| retain their literal physical bands, while the releasing child and
||| owner exchange bands. Each result means the independent inspector
||| succeeded; this is not a swap or a proof of arbitrary roster transport.
public export
0 r248FourRangeReadback :
  [r247R213InspectLeft >>= r248AttachedRangeEvidence,
   r248R213InspectRight >>= r248AttachedRangeEvidence,
   r248InspectNativeRange (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 2 4 2
     (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan)) >>= r248AttachedRangeEvidence,
   r248InspectNativeRange (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 10 4 2
     (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan)) >>= r248AttachedRangeEvidence] =
  [Just (2, 7, 8, 5, ServiceA, 6, 6, 7, [(6, OInsertTag), (6, ORetireTag), (6, ORemoveTag)]),
   Just (10, 7, 0, 1, ServiceA, 14, 2, 15, [(2, OInsertTag), (2, ORetireTag), (2, ORemoveTag)]),
   Just (2, 7, 8, 1, ServiceA, 6, 6, 7, [(6, OInsertTag), (6, ORetireTag), (6, ORemoveTag)]),
   Just (10, 7, 0, 5, ServiceA, 14, 2, 15, [(2, OInsertTag), (2, ORetireTag), (2, ORemoveTag)])]
r248FourRangeReadback = Refl
