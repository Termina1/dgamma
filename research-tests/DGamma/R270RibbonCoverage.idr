module DGamma.R270RibbonCoverage

import DGamma.Calculus
import DGamma.CP3
import DGamma.R268ContiguousRibbon
import DGamma.R268ImageRibbon

%default total
%unbound_implicits off

||| The complete image ribbon is consecutive from the specified slot.
||| An empty ribbon does not assert that a first image exists.
public export
0 R270RibbonCoverage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {points : List Nat} -> Nat -> R268ImageRibbon tape points -> Type
R270RibbonCoverage start R268ImagesEnd = Unit
R270RibbonCoverage start ribbon@(R268ImageThen {at} _ _) = (at = start, R268ContiguousRibbon ribbon)
