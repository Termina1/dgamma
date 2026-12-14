module DGamma.R248R213RightObserved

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
import DGamma.R248R213InspectRight
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| The authentic original second opening has coordinate 10, seven
||| subsequent owner/attachment cells, and no later native suffix.
public export
0 r248R213RightObserved :
  map (\block => (transitionCount (traceBeforeBlock block), transitionCount (blockBody block),
    transitionCount (traceAfterBlock block))) r248R213InspectRight = Just (10, 7, 0)
r248R213RightObserved = Refl
