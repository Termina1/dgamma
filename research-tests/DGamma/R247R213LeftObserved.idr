module DGamma.R247R213LeftObserved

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
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| The restricted checker actually succeeds on the original R213 tape:
||| opening at coordinate 2, seven body cells thereafter (including the
||| entire root postlude), and eight native cells after that owner.
public export
0 r247R213LeftObserved :
  map (\block => (transitionCount (traceBeforeBlock block), transitionCount (blockBody block),
    transitionCount (traceAfterBlock block))) r247R213InspectLeft = Just (2, 7, 8)
r247R213LeftObserved = Refl
