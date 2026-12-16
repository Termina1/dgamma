module DGamma.L2R108ReadEmptyPayload

import Data.DPair
import Data.List
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R108EmptyPayload

%default total
%unbound_implicits off

||| Decide emptiness from the three actual lists without running any effect.
export
readEmptyPayload : {key, world, error : Type} -> {value : key -> Type} ->
  (comp : Component key value world error) -> Either (Subset Unit (\_ => Not (EmptyPayload comp))) (EmptyPayload comp)
readEmptyPayload (MkComponent (MkCoeffectSpec (_ :: _) _) _ _) = Left (Element () (\claim => absurd (noDependencies claim)))
readEmptyPayload (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec (_ :: _) _) _) = Left (Element () (\claim => absurd (noDeclarations claim)))
readEmptyPayload (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec [] _) (_ :: _)) = Left (Element () (\claim => absurd (noProgram claim)))
readEmptyPayload (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec [] _) []) = Right (MkEmptyPayload Refl Refl Refl)
