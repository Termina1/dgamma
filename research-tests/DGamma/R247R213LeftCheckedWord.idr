module DGamma.R247R213LeftCheckedWord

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
import DGamma.R222SerialCheckedReplay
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

||| Read every native request in the checker-returned owner interval. The
||| child and root controls really belong to this complete original body;
||| this is not a request list attached by hand or a different reached tape.
public export
0 r247R213LeftCheckedWord :
  map (\block => macroNativeWord (MoreTransitions (beginTransition (blockOpening block)) (blockBody block))) r247R213InspectLeft =
  Just [LBegin 4, OInsert 5 (ChildOf 4) providerComponent, ORetire 5, LAdvance 4, ORemove 5,
        OInsert 6 Root providerComponent, ORetire 6, ORemove 6]
r247R213LeftCheckedWord = Refl
