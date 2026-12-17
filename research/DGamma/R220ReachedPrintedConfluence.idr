module DGamma.R220ReachedPrintedConfluence

import DGamma.Calculus
import DGamma.CP3
import DGamma.R220PrintedIndependence
import DGamma.Section3Example

import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedPrintedPremises
import DGamma.R174O17ProvisionProtocol
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.R220ReachedPrintedApplication
import DGamma.R220ReachedPrintedInputs
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpretation-relative application to the licensed eighteen-edge pair
||| with the split callbacks and ambient silence. Not an application with
||| Def. 47 atomic registration, and does not use native replay independence.
export
0 licensedPairReachedPrintedConfluence : PairPrintedApplication pairInputs
licensedPairReachedPrintedConfluence = applyPrintedPair
  {left = pairAB} {right = pairBA} pairInputs reachedPairInputs reachedABSplitCallbacks reachedBASplitCallbacks
