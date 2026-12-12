module DGamma.R233RepairEvidence

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R220BATrajectory
import DGamma.R221BABlockShape
import DGamma.R221BABlockFirst
import DGamma.R221BABlockSecond
import DGamma.R221BABlockFields
import DGamma.R221PairReadSupport
import DGamma.R222MacroOccurrence
import DGamma.R222MacroEndpoint
import DGamma.R223ReturnedReplay
import DGamma.R231Cut16Body
import DGamma.R232ForcedTailExtension
import DGamma.R232RepairedCut
import DGamma.R232RepairPositiveRead
import DGamma.R233TypedBody
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The two promoted controls are *inside* the newly selected source
||| body, at body slots 5/6 (whole-run 16/17) after the checked birth.
export
0 r233SourceDisposal :
  ((hit : LocatedActionOccurrence (ORetire 2) (licensedTrace r213PairPlan) **
    (locatedActionOrdinal hit = 16, transitionTag (locatedTransition hit) = ORetireTag)),
   (hit : LocatedActionOccurrence (ORemove 2) (licensedTrace r213PairPlan) **
    (locatedActionOrdinal hit = 17, transitionTag (locatedTransition hit) = ORemoveTag)))
r233SourceDisposal =
  (r233ReadBlockPayload (licensedTrace r213PairPlan) repairedRightBlock (FS (FS (FS (FS (FS FZ)))))
      16 (ORetire 2) ORetireTag Refl Refl,
   r233ReadBlockPayload (licensedTrace r213PairPlan) repairedRightBlock (FS (FS (FS (FS (FS (FS FZ))))))
      17 (ORemove 2) ORemoveTag Refl Refl)

||| Read the corresponding real controls inside the reached right body,
||| not in a second evaluator run or by searching the external action word.
export
0 r233ReachedDisposal :
  ((hit : LocatedActionOccurrence (ORetire 6) (licensedTrace (DPair.snd r220BAPlan)) **
    (locatedActionOrdinal hit = 8, transitionTag (locatedTransition hit) = ORetireTag)),
   (hit : LocatedActionOccurrence (ORemove 6) (licensedTrace (DPair.snd r220BAPlan)) **
    (locatedActionOrdinal hit = 9, transitionTag (locatedTransition hit) = ORemoveTag)))
r233ReachedDisposal =
  (r233ReadBlockPayload (licensedTrace (DPair.snd r220BAPlan)) r221BABlock0 (FS (FS (FS (FS (FS FZ)))))
      8 (ORetire 6) ORetireTag Refl Refl,
   r233ReadBlockPayload (licensedTrace (DPair.snd r220BAPlan)) r221BABlock0 (FS (FS (FS (FS (FS (FS FZ))))))
      9 (ORemove 6) ORemoveTag Refl Refl)
