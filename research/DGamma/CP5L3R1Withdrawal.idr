module DGamma.CP5L3R1Withdrawal

import DGamma.Calculus
import DGamma.CP3
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Both actual original lookup outcomes give the stored survivor absence.
||| A raw withdrawal name or discarded generation alone is not the input.
export
0 l3r1WithdrawnCanonicalMissing :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {selected : name} ->
  {original, canonical : SystemState name key value world error} ->
  WithdrawnNameResult nameEq selected original canonical ->
  lookupFiber {name = name} {key = key} {value = value} {world = world}
    {error = error} @{nameEq} selected (registry canonical) = Nothing
l3r1WithdrawnCanonicalMissing (VestigialNameWithdrawn _ _ _ _ _ missing) = missing
l3r1WithdrawnCanonicalMissing (NameAlreadyAbsent _ missing) = missing
