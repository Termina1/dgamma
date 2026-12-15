module DGamma.CP5L3R22R21EventDescriptor

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7FixtureComponents

%default total
%unbound_implicits off

||| Expected readback of the single retained event on each existing R21
||| tape. The next check connects both descriptors to the real scanner words.
public export
l3r22R21EventDescriptor : Bool -> RegistrationEvent Nat Void Unit Void (const Unit)
l3r22R21EventDescriptor False = MkRegistrationEvent 1 0 (l3r7FixtureComponent 3)
  (MkRegistrationGeneration 1 3) (Just (MkRegistrationActivation (MkRegistrationGeneration 0 0) 2)) 0
l3r22R21EventDescriptor True = MkRegistrationEvent 2 0 (l3r7FixtureComponent 3)
  (MkRegistrationGeneration 2 5) (Just (MkRegistrationActivation (MkRegistrationGeneration 0 0) 4)) 0
