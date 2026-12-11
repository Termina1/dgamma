module DGamma.R221PairReadSupport

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R221PhysicalOccurrence
import DGamma.R213TwoProvisionBlocks
import DGamma.R221BABlockFirst
import DGamma.R221BABlockSecond
import DGamma.CP5RawClosingRankSpike
import DGamma.Core
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Actual source-body reads: the attached forced roots of the two AB blocks,
||| not global slots relabeled as body witnesses. Offset four follows the
||| four physical core edges and does not include the separate opening.
export
0 r221ABForcedBodyBirths :
  ((six : LocatedActionOccurrence (OInsert 6 Root providerComponent) (blockBody r213PairLeftBlock) **
      locatedActionOrdinal six = 4),
   (two : LocatedActionOccurrence (OInsert 2 Root providerComponent) (blockBody r213PairRightBlock) **
      locatedActionOrdinal two = 4))
r221ABForcedBodyBirths =
  (r221LocateRead (blockBody r213PairLeftBlock) 4 (OInsert 6 Root providerComponent) Refl,
   r221LocateRead (blockBody r213PairRightBlock) 4 (OInsert 2 Root providerComponent) Refl)
