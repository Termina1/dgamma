module DGamma.R248BilateralFinishSlots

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
import DGamma.R248ToyFinishAt
import DGamma.R248ToyControlRead
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| The two same-actor Finish pairs in actual origin order, with physical
||| locations and independently preserved pre-/post-generation scans. This
||| does not assert equality of the two actors' foreign control environments.
public export
0 r248BilateralFinishSlots :
  ((hit : LocatedActionOccurrence (LAdvance 4) (licensedTrace r213PairPlan) **
     (locatedActionOrdinal hit = 5, r240TagAt 5 (licensedTrace r213PairPlan) = Just LFinishTag,
      scanFinalLive (scanGenerations (the (DecEq Nat) %search) Z [] (appendTransitions (beforeActionOccurrence hit)
        (MoreTransitions (locatedTransition hit) NoTransitions))) =
      scanFinalLive (scanGenerations (the (DecEq Nat) %search) Z [] (beforeActionOccurrence hit)))),
   (hit : LocatedActionOccurrence (LAdvance 4) (licensedTrace (snd r220BAPlan)) **
     (locatedActionOrdinal hit = 13, r240TagAt 13 (licensedTrace (snd r220BAPlan)) = Just LFinishTag,
      scanFinalLive (scanGenerations (the (DecEq Nat) %search) Z [] (appendTransitions (beforeActionOccurrence hit)
        (MoreTransitions (locatedTransition hit) NoTransitions))) =
      scanFinalLive (scanGenerations (the (DecEq Nat) %search) Z [] (beforeActionOccurrence hit)))),
   (hit : LocatedActionOccurrence (LAdvance 0) (licensedTrace r213PairPlan) **
     (locatedActionOrdinal hit = 13, r240TagAt 13 (licensedTrace r213PairPlan) = Just LFinishTag,
      scanFinalLive (scanGenerations (the (DecEq Nat) %search) Z [] (appendTransitions (beforeActionOccurrence hit)
        (MoreTransitions (locatedTransition hit) NoTransitions))) =
      scanFinalLive (scanGenerations (the (DecEq Nat) %search) Z [] (beforeActionOccurrence hit)))),
   (hit : LocatedActionOccurrence (LAdvance 0) (licensedTrace (snd r220BAPlan)) **
     (locatedActionOrdinal hit = 5, r240TagAt 5 (licensedTrace (snd r220BAPlan)) = Just LFinishTag,
      scanFinalLive (scanGenerations (the (DecEq Nat) %search) Z [] (appendTransitions (beforeActionOccurrence hit)
        (MoreTransitions (locatedTransition hit) NoTransitions))) =
      scanFinalLive (scanGenerations (the (DecEq Nat) %search) Z [] (beforeActionOccurrence hit)))))
r248BilateralFinishSlots =
  (r248ToyFinishAt (licensedTrace r213PairPlan) (FS (FS (FS (FS (FS FZ))))) 4 Refl,
   r248ToyFinishAt (licensedTrace (snd r220BAPlan)) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))) 4 Refl,
   r248ToyFinishAt (licensedTrace r213PairPlan) (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))) 0 Refl,
   r248ToyFinishAt (licensedTrace (snd r220BAPlan)) (FS (FS (FS (FS (FS FZ))))) 0 Refl)
