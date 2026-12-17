module DGamma.R248ReturnedUniqueBirths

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
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R248ToyControlRead
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| All authentic BA registrations at the same raw name have the same
||| physical insertion ordinal. Inspect actual BA birth labels; this does
||| not borrow uniqueness from the AB hand-built block grammar.
public export
0 r248ReturnedUniqueBirths :
  UniqueRawNameInsertions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (licensedTrace (snd r220BAPlan))
r248ReturnedUniqueBirths = MkUniqueRawNameInsertions
  (\selected, parent1, parent2, component1, component2, first, second =>
    trans (atBirth selected (locatedActionOrdinal first)
      (rawInsertionNameAtLocated Nat ToyKey ToyRuntime String ToyValue (licensedTrace (snd r220BAPlan)) selected parent1 component1 first))
      (sym (atBirth selected (locatedActionOrdinal second)
        (rawInsertionNameAtLocated Nat ToyKey ToyRuntime String ToyValue (licensedTrace (snd r220BAPlan)) selected parent2 component2 second))))
  where
    expected : Nat -> Nat
    expected 0 = 1
    expected 1 = 3
    expected 2 = 15
    expected 4 = 0
    expected 5 = 11
    expected 6 = 7
    expected _ = 0

    0 atBirth : (selected, ordinal : Nat) ->
      rawInsertionNameAt Nat ToyKey ToyRuntime String ToyValue ordinal (licensedTrace (snd r220BAPlan)) = Just selected ->
      ordinal = expected selected
    atBirth selected Z read = rewrite sym (justInjective read) in Refl
    atBirth selected (S Z) read = rewrite sym (justInjective read) in Refl
    atBirth selected (S (S Z)) read = case read of Refl impossible
    atBirth selected (S (S (S Z))) read = rewrite sym (justInjective read) in Refl
    atBirth selected (S (S (S (S Z)))) read = case read of Refl impossible
    atBirth selected (S (S (S (S (S Z))))) read = case read of Refl impossible
    atBirth selected (S (S (S (S (S (S Z)))))) read = case read of Refl impossible
    atBirth selected (S (S (S (S (S (S (S Z))))))) read = rewrite sym (justInjective read) in Refl
    atBirth selected (S (S (S (S (S (S (S (S Z)))))))) read = case read of Refl impossible
    atBirth selected (S (S (S (S (S (S (S (S (S Z))))))))) read = case read of Refl impossible
    atBirth selected (S (S (S (S (S (S (S (S (S (S Z)))))))))) read = case read of Refl impossible
    atBirth selected (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) read = rewrite sym (justInjective read) in Refl
    atBirth selected (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))) read = case read of Refl impossible
    atBirth selected (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))) read = case read of Refl impossible
    atBirth selected (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))))) read = case read of Refl impossible
    atBirth selected (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))))) read = rewrite sym (justInjective read) in Refl
    atBirth selected (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))))))) read = case read of Refl impossible
    atBirth selected (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))))))) read = case read of Refl impossible
    atBirth selected (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S later)))))))))))))))))) read = case read of Refl impossible
