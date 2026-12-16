module DGamma.CP5L3R16CrossedOneHistoricalMatch

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12FixtureActivations
import DGamma.CP5L3R12RawDiscardIndex
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The event data at the two real 1@2 births can be matched under identity
||| even though neither event is a CP3 SurvivingRegistration. These are the
||| actual discard-index events; the positions are CP3's survivor counters,
||| not an assertion about all-birth iterator positions.
public export
0 l3r16CrossedOneHistoricalMatch : (sideL, sideR : Bool) ->
  RegistrationEventMatch identityRegistrationGenerationBijection
    (registrationEventAt @{the (DecEq Nat) %search} 2
      (l3r12RawDiscardIndex (the (DecEq Nat) %search) 2 0 emptyRegistrationIndex (l3r7FixtureWord sideL))
      1 0 (l3r7FixtureComponent 1))
    (registrationEventAt @{the (DecEq Nat) %search} 2
      (l3r12RawDiscardIndex (the (DecEq Nat) %search) 2 0 emptyRegistrationIndex (l3r7FixtureWord sideR))
      1 0 (l3r7FixtureComponent 1))
l3r16CrossedOneHistoricalMatch sideL sideR = MkRegistrationEventMatch Refl
  (MkRegistrationActivation (MkRegistrationGeneration 0 0) 1) (MkRegistrationActivation (MkRegistrationGeneration 0 0) 1)
  (fst (l3r12FixtureActivations sideL)) (fst (l3r12FixtureActivations sideR)) Refl Refl Refl
