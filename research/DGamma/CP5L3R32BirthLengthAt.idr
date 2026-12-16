module DGamma.CP5L3R32BirthLengthAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R32LocatedGeneratedBirth
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Pair two actual original births. Only the peer's current stamp and the
||| two birth-program lengths are constrained, not either final fiber's row.
public export
record L3R32BirthLengthAt
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name)
  {sourceFirst, sourceFinal, peerFirst, peerFinal : SystemState name key value world error}
  (source : Transitions sourceFirst sourceFinal)
  (peer : Transitions peerFirst peerFinal)
  (peerCurrent : GenerationEnvironment name)
  (selected, image : name) (sourceStamp : RegistrationGeneration name) where
  constructor MkL3R32BirthLengthAt
  sourceBirth : L3R32LocatedGeneratedBirth name key world error value source selected sourceStamp
  peerStamp : RegistrationGeneration name
  0 peerStampCurrent : lookupCurrentGeneration @{nameEq} image peerCurrent = Just peerStamp
  imageBirth : L3R32LocatedGeneratedBirth name key world error value peer image peerStamp
  0 birthProgramLengthEqual :
    length (componentProgram (birthComponent sourceBirth)) =
    length (componentProgram (birthComponent imageBirth))
