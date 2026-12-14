module DGamma.R248BilateralLiveMatrix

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
import DGamma.CP4DeletionGenerationScan
import DGamma.R221BABlockShape
import DGamma.R248NativeCutScan
import DGamma.R248LiveAt
import DGamma.R248ToyControlRead
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Physical cuts on each tape, in the order 5/6/7, 9/10, 13/14/15,
||| 17/18. Observe both Advance/Remove windows and the native withdrawn
||| generations, including their different physical ordinals. Each row
||| uses its own scan from empty. No paired map populates either column.
public export
0 r248BilateralLiveMatrix :
  [r248LiveAt (the (DecEq Nat) %search) 5 (licensedTrace r213PairPlan),
   r248LiveAt (the (DecEq Nat) %search) 6 (licensedTrace r213PairPlan),
   r248LiveAt (the (DecEq Nat) %search) 7 (licensedTrace r213PairPlan),
   r248LiveAt (the (DecEq Nat) %search) 9 (licensedTrace r213PairPlan),
   r248LiveAt (the (DecEq Nat) %search) 10 (licensedTrace r213PairPlan),
   r248LiveAt (the (DecEq Nat) %search) 13 (licensedTrace r213PairPlan),
   r248LiveAt (the (DecEq Nat) %search) 14 (licensedTrace r213PairPlan),
   r248LiveAt (the (DecEq Nat) %search) 15 (licensedTrace r213PairPlan),
   r248LiveAt (the (DecEq Nat) %search) 17 (licensedTrace r213PairPlan),
   r248LiveAt (the (DecEq Nat) %search) 18 (licensedTrace r213PairPlan),
   r248LiveAt (the (DecEq Nat) %search) 5 (licensedTrace (snd r220BAPlan)),
   r248LiveAt (the (DecEq Nat) %search) 6 (licensedTrace (snd r220BAPlan)),
   r248LiveAt (the (DecEq Nat) %search) 7 (licensedTrace (snd r220BAPlan)),
   r248LiveAt (the (DecEq Nat) %search) 9 (licensedTrace (snd r220BAPlan)),
   r248LiveAt (the (DecEq Nat) %search) 10 (licensedTrace (snd r220BAPlan)),
   r248LiveAt (the (DecEq Nat) %search) 13 (licensedTrace (snd r220BAPlan)),
   r248LiveAt (the (DecEq Nat) %search) 14 (licensedTrace (snd r220BAPlan)),
   r248LiveAt (the (DecEq Nat) %search) 15 (licensedTrace (snd r220BAPlan)),
   r248LiveAt (the (DecEq Nat) %search) 17 (licensedTrace (snd r220BAPlan)),
   r248LiveAt (the (DecEq Nat) %search) 18 (licensedTrace (snd r220BAPlan))] =
  [[(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1), (5, MkRegistrationGeneration 5 3)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1), (5, MkRegistrationGeneration 5 3)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1), (6, MkRegistrationGeneration 6 7)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1), (1, MkRegistrationGeneration 1 11)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1), (1, MkRegistrationGeneration 1 11)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1), (2, MkRegistrationGeneration 2 15)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1), (1, MkRegistrationGeneration 1 3)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1), (1, MkRegistrationGeneration 1 3)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1), (6, MkRegistrationGeneration 6 7)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1), (5, MkRegistrationGeneration 5 11)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1), (5, MkRegistrationGeneration 5 11)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1), (2, MkRegistrationGeneration 2 15)],
   [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1)]]
r248BilateralLiveMatrix = Refl
