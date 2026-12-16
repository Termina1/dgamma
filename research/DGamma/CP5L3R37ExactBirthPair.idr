module DGamma.CP5L3R37ExactBirthPair

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Two native checked child insertions carrying the very same component.
||| Their parent names are independent. The witness stores no matched parent,
||| pending slot/tag, ancestry, uninterrupted suffix, or final fiber relation.
public export
record L3R37ExactBirthPair
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name)
  {0 sourceFirst, sourceFinal, peerFirst, peerFinal : SystemState name key value world error}
  (0 source : Transitions sourceFirst sourceFinal)
  (0 peer : Transitions peerFirst peerFinal)
  (0 peerCurrent : GenerationEnvironment name)
  (0 selected, image : name) (0 sourceStamp : RegistrationGeneration name) where
  constructor MkL3R37ExactBirthPair
  0 commonBirthComponent : Component key value world error
  0 sourceBirthParent : name
  0 peerBirthParent : name
  0 sourceInsertion : LocatedGeneratedRegistration selected sourceBirthParent commonBirthComponent source
  0 peerInsertion : LocatedGeneratedRegistration image peerBirthParent commonBirthComponent peer
  0 sourceInsertionStamp : sourceStamp = registrationGeneration sourceInsertion
  0 peerInsertionCurrent : lookupCurrentGeneration @{nameEq} image peerCurrent =
    Just (registrationGeneration peerInsertion)
