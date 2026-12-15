module DGamma.R268RibbonWord

import DGamma.Calculus
import DGamma.CP3
import DGamma.R268ImageRibbon

%default total
%unbound_implicits off

||| Read every image's action and tag without collapsing repeated labels.
||| This projection does not assert that the word forms a native segment.
public export
0 r268RibbonWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {points : List Nat} -> R268ImageRibbon tape points -> List (Action name key value world error, RuleTag)
r268RibbonWord R268ImagesEnd = []
r268RibbonWord (R268ImageThen {request} {tag} _ tail) = (request, tag) :: r268RibbonWord tail
