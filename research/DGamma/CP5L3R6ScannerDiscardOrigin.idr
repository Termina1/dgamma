module DGamma.CP5L3R6ScannerDiscardOrigin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Evidence to be recovered from the actual discard constructor. The child
||| lies at an exact site of the scanned segment and the parent activation
||| points to a native Insert of the encompassing original trace.
public export
record L3R6ScannerDiscardOrigin
  (name, key, world, error : Type) (value : key -> Type) (nameEq : DecEq name)
  {initial, finalState, start, end : SystemState name key value world error}
  (whole : Transitions initial finalState) (ordinal : Nat)
  (segment : Transitions start end) (stamp : RegistrationGeneration name) where
  constructor MkL3R6ScannerDiscardOrigin
  discardChild : name
  discardParent : name
  discardComponent : Component key value world error
  discardChildBirth : LocatedActionOccurrence (OInsert discardChild (ChildOf discardParent) discardComponent) segment
  discardIndex : RegistrationIndexState name
  discardActivation : RegistrationActivation name
  0 discardStampExact : stamp = MkRegistrationGeneration discardChild (ordinal + locatedActionOrdinal discardChildBirth)
  0 discardActivationFound : eventParentActivation
    (registrationEventAt @{nameEq} (ordinal + locatedActionOrdinal discardChildBirth) discardIndex
      discardChild discardParent discardComponent) = Just discardActivation
  0 discardCloses : ActionOccurs (LUnload discardParent) (afterActionOccurrence discardChildBirth)
  0 discardParentBirth : CurrentGenerationBirth name key world error value whole discardParent
    (activationParentGeneration discardActivation)
