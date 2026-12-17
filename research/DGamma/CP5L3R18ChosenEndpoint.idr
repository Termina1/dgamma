module DGamma.CP5L3R18ChosenEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ClosingRow
import Decidable.Equality

%default total
%unbound_implicits off

||| The result existentially chooses a raw bijection. The original tree,
||| historical map, and original CP3 witness remain fixed. On each direction
||| of the new bijection either the input raw image is unchanged (so its
||| coupling proof still applies), or both ends of the new edge are current
||| discarded children. This exception does not equate historical images
||| with the chosen raw images. The endpoint still has all CP3 clauses.
public export
record L3R18ChosenEndpoint
  {name, key, world, error : Type} {value : key -> Type}
  {initial, endL, endR : SystemState name key value world error}
  {left : Transitions initial endL} {right : Transitions initial endR}
  (nameEq : DecEq name) (keyEq : DecEq key)
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) where
  constructor MkL3R18ChosenEndpoint
  chosen : NameBijection name
  0 forwardScope : (actor : name) -> Either
    (renameForward chosen actor = renameForward (currentNameBijection (endpointRenaming inputs)) actor)
    ( L3R18ClosingRow nameEq (leftFinalGenerations (generatedRegistrationTree inputs))
        (leftDeletedGenerations (generatedRegistrationTree inputs)) endL actor,
      L3R18ClosingRow nameEq (rightFinalGenerations (generatedRegistrationTree inputs))
        (rightDeletedGenerations (generatedRegistrationTree inputs)) endR (renameForward chosen actor) )
  0 backwardScope : (actor : name) -> Either
    (renameBackward chosen actor = renameBackward (currentNameBijection (endpointRenaming inputs)) actor)
    ( L3R18ClosingRow nameEq (rightFinalGenerations (generatedRegistrationTree inputs))
        (rightDeletedGenerations (generatedRegistrationTree inputs)) endR actor,
      L3R18ClosingRow nameEq (leftFinalGenerations (generatedRegistrationTree inputs))
        (leftDeletedGenerations (generatedRegistrationTree inputs)) endL (renameBackward chosen actor) )
  0 chosenEndpoint : SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) chosen
