module DGamma.R248BACrossedRetireSlots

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
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5RawClosingRankSpike
import DGamma.R221PhysicalOccurrence
import DGamma.R221BABlockShape
import DGamma.R248GeneratedRetirementFromHit
import DGamma.R248ToyControlRead
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Authentic BA cannot exchange two same-kind packets at the same
||| generation by choosing another physical occurrence. Each selected
||| child's Retire action occurs at exactly one native coordinate.
public export
0 r248BACrossedRetireSlots :
  (((position : Nat) -> rawClosingActionAt Nat ToyKey ToyRuntime String ToyValue position (licensedTrace (snd r220BAPlan)) = Just (ORetire 5) -> position = 12),
   ((position : Nat) -> rawClosingActionAt Nat ToyKey ToyRuntime String ToyValue position (licensedTrace (snd r220BAPlan)) = Just (ORetire 1) -> position = 4))
r248BACrossedRetireSlots = (five, one)
  where
    0 five : (position : Nat) -> rawClosingActionAt Nat ToyKey ToyRuntime String ToyValue position (licensedTrace (snd r220BAPlan)) = Just (ORetire 5) -> position = 12
    five Z observed = case observed of Refl impossible
    five (S Z) observed = case observed of Refl impossible
    five (S (S Z)) observed = case observed of Refl impossible
    five (S (S (S Z))) observed = case observed of Refl impossible
    five (S (S (S (S Z)))) observed = case observed of Refl impossible
    five (S (S (S (S (S Z))))) observed = case observed of Refl impossible
    five (S (S (S (S (S (S Z)))))) observed = case observed of Refl impossible
    five (S (S (S (S (S (S (S Z))))))) observed = case observed of Refl impossible
    five (S (S (S (S (S (S (S (S Z)))))))) observed = case observed of Refl impossible
    five (S (S (S (S (S (S (S (S (S Z))))))))) observed = case observed of Refl impossible
    five (S (S (S (S (S (S (S (S (S (S Z)))))))))) observed = case observed of Refl impossible
    five (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) observed = case observed of Refl impossible
    five (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))) observed = Refl
    five (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))) observed = case observed of Refl impossible
    five (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))))) observed = case observed of Refl impossible
    five (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))))) observed = case observed of Refl impossible
    five (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))))))) observed = case observed of Refl impossible
    five (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))))))) observed = case observed of Refl impossible
    five (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S later)))))))))))))))))) observed = case observed of Refl impossible
    0 one : (position : Nat) -> rawClosingActionAt Nat ToyKey ToyRuntime String ToyValue position (licensedTrace (snd r220BAPlan)) = Just (ORetire 1) -> position = 4
    one Z observed = case observed of Refl impossible
    one (S Z) observed = case observed of Refl impossible
    one (S (S Z)) observed = case observed of Refl impossible
    one (S (S (S Z))) observed = case observed of Refl impossible
    one (S (S (S (S Z)))) observed = Refl
    one (S (S (S (S (S Z))))) observed = case observed of Refl impossible
    one (S (S (S (S (S (S Z)))))) observed = case observed of Refl impossible
    one (S (S (S (S (S (S (S Z))))))) observed = case observed of Refl impossible
    one (S (S (S (S (S (S (S (S Z)))))))) observed = case observed of Refl impossible
    one (S (S (S (S (S (S (S (S (S Z))))))))) observed = case observed of Refl impossible
    one (S (S (S (S (S (S (S (S (S (S Z)))))))))) observed = case observed of Refl impossible
    one (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) observed = case observed of Refl impossible
    one (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))) observed = case observed of Refl impossible
    one (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))) observed = case observed of Refl impossible
    one (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))))) observed = case observed of Refl impossible
    one (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))))) observed = case observed of Refl impossible
    one (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))))))) observed = case observed of Refl impossible
    one (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))))))) observed = case observed of Refl impossible
    one (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S later)))))))))))))))))) observed = case observed of Refl impossible
