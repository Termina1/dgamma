module DGamma.R225LegacyLayoutSelection

import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReachedBlocksSpike
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Append the witness to its actual prefix, retaining list positions.
export
legacyUnderPrefix : {name : Type} -> {actor : name} -> {tail : List name} ->
  (leading : List name) -> Elem actor tail -> Elem actor (leading ++ tail)
legacyUnderPrefix [] member = member
legacyUnderPrefix (_ :: rest) member = There (legacyUnderPrefix rest member)
