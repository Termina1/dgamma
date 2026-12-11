module DGamma.R221PairReadExample

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R221PhysicalOccurrence
import DGamma.R221PairReadApplication
import DGamma.R221PairReadReturn
import DGamma.R221BirthWitness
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

||| Non-vacuity input: the actual AB forced-root O-Insert 6 occupies native
||| slot seven. Its dependent location is reconstructed from that one read.
export
0 r221ActualSourceSix :
  (birth : LocatedActionOccurrence (OInsert 6 Root providerComponent) (licensedTrace r213PairPlan) **
    locatedActionOrdinal birth = 7)
r221ActualSourceSix = r221LocateRead (licensedTrace r213PairPlan) 7 (OInsert 6 Root providerComponent) Refl

||| Apply the uniform transport to the genuine 6@7 birth, obtaining native
||| BA birth 2@15 (not an independently supplied target or a roster cell).
export
0 r221ActualSixToTwo :
  (birth : LocatedActionOccurrence (OInsert 2 Root providerComponent) (licensedTrace (snd r220BAPlan)) **
    locatedActionOrdinal birth = 15)
r221ActualSixToTwo = r221ApplyLocatedAt locatedActionOrdinal locatedActionOrdinal
  (renameForward r220PositionSwap) 7 r221ForwardBirth r221ActualSourceSix

||| Starting with the BA birth produced above, the reverse query genuinely
||| returns an AB insertion of the same original component at native slot 7.
export
0 r221ActualTwoReturnsSix :
  (birth : LocatedActionOccurrence (OInsert 6 Root providerComponent) (licensedTrace r213PairPlan) **
    locatedActionOrdinal birth = 7)
r221ActualTwoReturnsSix = r221ApplyLocatedAt locatedActionOrdinal locatedActionOrdinal
  (renameBackward r220PositionSwap) 15 r221BackwardBirth r221ActualSixToTwo
