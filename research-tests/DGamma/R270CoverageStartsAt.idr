module DGamma.R270CoverageStartsAt

import DGamma.Calculus
import DGamma.CP3
import DGamma.R268ImageRibbon
import DGamma.R269RibbonStartsAt
import DGamma.R270RibbonCoverage

%default total
%unbound_implicits off

||| Forget the tail adjacency, retaining the exact R269 first cut.
public export
0 r270CoverageStartsAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {points : List Nat} -> {at : Nat} -> (ribbon : R268ImageRibbon tape points) ->
  R270RibbonCoverage at ribbon -> R269RibbonStartsAt at ribbon
r270CoverageStartsAt R268ImagesEnd () = ()
r270CoverageStartsAt (R268ImageThen _ _) (exact, _) = exact
