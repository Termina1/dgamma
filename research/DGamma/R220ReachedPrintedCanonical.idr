module DGamma.R220ReachedPrintedCanonical

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Core
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5ReachedPrintedPremises
import DGamma.CP5ReachedPruning
import DGamma.CP5ReachedProjectionPair
import DGamma.CP5ReachedProjectionSearch
import DGamma.CP5ReachedProjectionTape
import DGamma.CP5Theorem73ReachedPart1
import DGamma.CP5PrintedSimeq
import DGamma.CP5PrintedDef60
import DGamma.R174O17ProvisionProtocol
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.R220PrintedIndependence
import DGamma.R220ReachedPrintedInputs
import DGamma.Section3Example
import Decidable.Equality

%default total
%unbound_implicits off

||| Reached Part (1) on the original trajectories using their split-callback
||| interpretation and native ambient silence. No atomic-registration Def. 60
||| certificate or Phase-1 replay witness is used in this call.
export
0 licensedPairReachedCanonicalSelection :
  (projection : ReachedPairProjection r174ProvisionProtocol pairInputs **
    ReachedProjectionMinimum (projectedReference projection) (rightChronology (retainedBirthChronologies (projectedGuardInputs projection))))
licensedPairReachedCanonicalSelection = theorem73CanonicalSeedOrderFreePrinted
  (\_ => exactEquality) pairInputs reachedPairInputs reachedABSplitCallbacks reachedBASplitCallbacks

||| Both exact original effect observations and both Lemma-57-pruned
||| controls belong to the same guard-checked minimum of the actual pair.
export
0 licensedPairReachedCanonicalEndpoints : ReachedPrintedCanonicalResult {protocol = r174ProvisionProtocol} pairInputs
licensedPairReachedCanonicalEndpoints = theorem73CanonicalOrderFreePrinted
  (\_ => exactEquality) pairInputs reachedPairInputs reachedABSplitCallbacks reachedBASplitCallbacks
