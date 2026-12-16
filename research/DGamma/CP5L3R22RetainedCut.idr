module DGamma.CP5L3R22RetainedCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22IndexPrefix
import Decidable.Equality

%default total
%unbound_implicits off

||| One accepted retained event at its actual source cut. The certificate
||| refers to the original post-birth tape, not a reconstruction or endpoint.
public export
record L3R22RetainedCut
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name)
  {initial, finalState : SystemState name key value world error}
  (whole : Transitions initial finalState)
  (event : RegistrationEvent name key world error value) where
  constructor MkL3R22RetainedCut
  birthOrdinal : Nat
  birthIndex : RegistrationIndexState name
  beforeBirth : SystemState name key value world error
  afterBirth : SystemState name key value world error
  birthEdge : Transition beforeBirth afterBirth
  postBirthTape : Transitions afterBirth finalState
  0 retainedPrefix : L3R22IndexPrefix nameEq whole (MoreTransitions birthEdge postBirthTape) birthOrdinal birthIndex
  0 birthAction : transitionAction birthEdge = OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event)
  0 indexedEvent : event = registrationEventAt @{nameEq} birthOrdinal birthIndex
    (eventChild event) (eventParent event) (eventComponent event)
  0 retainedAtCut : SurvivingRegistration event postBirthTape
