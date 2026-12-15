module DGamma.CP5L3R14TagSignature

import DGamma.Calculus
import Data.List

%default total
%unbound_implicits off

||| Rank keys are the complete lists of optional registration tags, not
||| equality tests on callback functions or their inverse certificates.
public export
l3r14TagSignature : {world, error : Type} -> {value : Void -> Type} ->
  Component Void value world error -> List (Maybe Nat)
l3r14TagSignature component = map registrationYieldTag (componentProgram component)
