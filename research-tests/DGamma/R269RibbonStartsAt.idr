module DGamma.R269RibbonStartsAt

import Data.List
import DGamma.Calculus
import DGamma.R268ImageRibbon

%default total
%unbound_implicits off

||| First means first in the original pointed roster. An empty bundle
||| has no first-birth assertion, even when the owner residue is nonempty.
public export
0 R269RibbonStartsAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {points : List Nat} -> Nat -> R268ImageRibbon tape points -> Type
R269RibbonStartsAt absolute R268ImagesEnd = Unit
R269RibbonStartsAt absolute (R268ImageThen {at} _ _) = at = absolute
