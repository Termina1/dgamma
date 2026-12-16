module DGamma.CP5L3R23ClosingCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22IndexPrefix
import Decidable.Equality

%default total
%unbound_implicits off

||| The original scanner's discarded child, at its own physical insertion.
||| The closure certificate is about the parent and the actual post-birth
||| suffix. It does not imply the child itself has been removed.
public export
record L3R23ClosingCut
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name)
  {initial, finalState : SystemState name key value world error}
  (whole : Transitions initial finalState)
  (child, parent : name) (component : Component key value world error)
  (site : Nat) where
  constructor MkL3R23ClosingCut
  closingBirthIndex : RegistrationIndexState name
  beforeClosingBirth : SystemState name key value world error
  afterClosingBirth : SystemState name key value world error
  closingBirthEdge : Transition beforeClosingBirth afterClosingBirth
  postClosingBirth : Transitions afterClosingBirth finalState
  0 closingPrefix : L3R22IndexPrefix nameEq whole
    (MoreTransitions closingBirthEdge postClosingBirth) site closingBirthIndex
  0 closingBirthAction : transitionAction closingBirthEdge = OInsert child (ChildOf parent) component
  0 closureAtBirth : DeletedClosingRegistration
    (registrationEventAt @{nameEq} site closingBirthIndex child parent component) postClosingBirth
