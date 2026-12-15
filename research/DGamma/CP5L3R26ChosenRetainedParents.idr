module DGamma.CP5L3R26ChosenRetainedParents

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R25FinalRetainedPair
import Decidable.Equality

%default total
%unbound_implicits off

||| Chosen-map constraints on one and the same consumed R25 pair. The
||| endpoint parent cells need not themselves be retained. No assertion
||| is made about the map away from these exact children and parents.
public export
record L3R26ChosenRetainedParents
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {fixed : NameBijection name}
  {mapping : RegistrationGenerationBijection name}
  {finalL, finalR : SystemState name key value world error}
  {indexL, indexR : RegistrationIndexState name}
  {eventL, eventR : RegistrationEvent name key world error value}
  {matched : RegistrationEventMatch mapping eventL eventR}
  (raw : NameBijection name)
  (pair : L3R25FinalRetainedPair nameEq fixed finalL finalR indexL indexR matched) where
  constructor MkL3R26ChosenRetainedParents
  0 chosenChildForward : renameForward raw (eventChild eventL) = eventChild eventR
  0 chosenChildBackward : renameBackward raw (eventChild eventR) = eventChild eventL
  0 chosenParentRelation : ParentRelatedBy raw (fiberParent (finalChildL pair)) (fiberParent (finalChildR pair))
  0 chosenParentForward : renameForward raw (eventParent eventL) = eventParent eventR
  0 chosenParentBackward : renameBackward raw (eventParent eventR) = eventParent eventL
  0 chosenParentAgreesForward : renameForward raw (eventParent eventL) = renameForward fixed (eventParent eventL)
  0 chosenParentAgreesBackward : renameBackward raw (eventParent eventR) = renameBackward fixed (eventParent eventR)
