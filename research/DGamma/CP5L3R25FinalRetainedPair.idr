module DGamma.CP5L3R25FinalRetainedPair

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Static fields of the actual final children, on the very same consumed
||| event match. The parent stamps are still those of its historical
||| activations; parent controls are related by the original current map.
public export
record L3R25FinalRetainedPair
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (raw : NameBijection name)
  {mapping : RegistrationGenerationBijection name}
  (finalL, finalR : SystemState name key value world error)
  (indexL, indexR : RegistrationIndexState name)
  {eventL, eventR : RegistrationEvent name key world error value}
  (matched : RegistrationEventMatch mapping eventL eventR) where
  constructor MkL3R25FinalRetainedPair
  finalChildL : Fiber name key value world error
  finalChildR : Fiber name key value world error
  0 finalReadL : lookupFiber @{nameEq} (eventChild eventL) (registry finalL) = Just finalChildL
  0 finalReadR : lookupFiber @{nameEq} (eventChild eventR) (registry finalR) = Just finalChildR
  0 finalComponentL : fiberComponent finalChildL = eventComponent eventL
  0 finalComponentR : fiberComponent finalChildR = eventComponent eventR
  0 finalComponentAgreement : fiberComponent finalChildL = fiberComponent finalChildR
  0 finalParentL : fiberParent finalChildL = ChildOf (eventParent eventL)
  0 finalParentR : fiberParent finalChildR = ChildOf (eventParent eventR)
  0 finalParentStampL : lookupCurrentGeneration @{nameEq} (eventParent eventL) (indexedLiveGenerations indexL) =
    Just (activationParentGeneration (leftMatchedActivation matched))
  0 finalParentStampR : lookupCurrentGeneration @{nameEq} (eventParent eventR) (indexedLiveGenerations indexR) =
    Just (activationParentGeneration (rightMatchedActivation matched))
  0 finalParentForward : renameForward raw (eventParent eventL) = eventParent eventR
  0 finalParentBackward : renameBackward raw (eventParent eventR) = eventParent eventL
  0 finalParentsRelated : ParentRelatedBy raw (fiberParent finalChildL) (fiberParent finalChildR)
