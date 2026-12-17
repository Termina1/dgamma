module DGamma.R269MatchRibbonCut

import Data.List
import DGamma.Calculus
import DGamma.R239PhysicalTail
import DGamma.R268BeforeMeasured
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268SameCutTail
import DGamma.R269RibbonCoincides
import DGamma.R269RibbonStartsAt

%default total
%unbound_implicits off

public export
0 r269MatchRibbonCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {points : List Nat} -> {at : Nat} -> (cut : R268NativeCut tape at) -> (ribbon : R268ImageRibbon tape points) ->
  R269RibbonStartsAt at ribbon -> R269RibbonCoincides cut ribbon
r269MatchRibbonCut cut R268ImagesEnd _ = ()
r269MatchRibbonCut cut (R268ImageThen first _) same = (same, r268SameCutTail cut (r268BeforeMeasured first) (sym same))
