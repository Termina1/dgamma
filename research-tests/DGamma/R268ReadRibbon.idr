module DGamma.R268ReadRibbon

import DGamma.Calculus
import DGamma.CP3
import DGamma.R267BundleOrder
import DGamma.R268ImageRibbon
import DGamma.R268ReadImageWindow
import DGamma.R268ResolveRibbon
import DGamma.R268WindowVerdict

%default total
%unbound_implicits off

||| Follow the supplied order report on its exact tape. Only the full
||| adjacency branch can return a certified contiguous native window.
public export
0 r268ReadRibbon : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> (tape : Transitions initial final) ->
  {points : List Nat} -> (ribbon : R268ImageRibbon tape points) ->
  R267BundleOrder points -> R268WindowVerdict ribbon
r268ReadRibbon tape R268ImagesEnd R267OrderEnd = ()
r268ReadRibbon tape ribbon@(R268ImageThen first tail) order = case r268ResolveRibbon tape ribbon order of
  Left issue => Left issue
  Right covered => Right (covered, r268ReadImageWindow tape first tail covered)
