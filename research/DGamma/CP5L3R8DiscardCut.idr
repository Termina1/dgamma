module DGamma.CP5L3R8DiscardCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| One original cut in an ancestry walk. Its suffix closes, and its own
||| scanner activation names a strictly earlier yielding generation.
public export
record L3R8DiscardCut
  (name, key, world, error : Type) (value : key -> Type) (nameEq : DecEq name)
  {initial, finalState : SystemState name key value world error}
  (tape : Transitions initial finalState) (stamp : RegistrationGeneration name) where
  constructor MkL3R8DiscardCut
  cutClosing : DeletedGenerationClassification name key world error value nameEq tape stamp
  cutOrigin : L3R6ScannerDiscardOrigin name key world error value nameEq tape Z tape stamp
  0 cutParentEarlier : LT (generationBirthOrdinal (activationParentGeneration (discardActivation cutOrigin)))
    (generationBirthOrdinal stamp)
