module DGamma.L2R93ReadChildPayload

import Data.List
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93ChildPayloadFailure

%default total
%unbound_implicits off

||| The nonempty program branch does not inspect the head callback.
export
readChildPayload : (child : Component Bool (\_ => Unit) Unit String) ->
  Either (ChildPayloadFailure child) (EmptyChildPayload child)
readChildPayload (MkComponent (MkCoeffectSpec (_ :: _) _) _ _) =
  Left (NonemptyDependencies absurd)
readChildPayload (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec (_ :: _) _) _) =
  Left (NonemptyDeclarations absurd)
readChildPayload (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec [] _) (_ :: _)) =
  Left (NonemptyProgram absurd)
readChildPayload (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec [] _) []) =
  Right (MkEmptyChildPayload Refl Refl Refl)
