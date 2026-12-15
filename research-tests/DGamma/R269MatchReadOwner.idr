module DGamma.R269MatchReadOwner

import Data.List
import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R268ImageRibbon
import DGamma.R268JoinCuts
import DGamma.R268NativeCut
import DGamma.R269MatchRibbonCut
import DGamma.R269RibbonCoincides
import DGamma.R269RibbonStartsAt

%default total
%unbound_implicits off

||| Match the first ribbon cell to the actual joined owner split (the
||| same dependent cut used by R268), not a newly selected suffix.
public export
0 r269MatchReadOwner : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {points : List Nat} -> {at, width : Nat} -> (start : R268NativeCut tape at) ->
  (ownerRead : R268NativeCut (cutBack start) width) -> (ribbon : R268ImageRibbon tape points) ->
  R269RibbonStartsAt (at + transitionCount (cutFront ownerRead)) ribbon ->
  R269RibbonCoincides (r268JoinCuts start ownerRead) ribbon
r269MatchReadOwner {at} start ownerRead ribbon native = r269MatchRibbonCut (r268JoinCuts start ownerRead) ribbon
  (replace {p = \slot => R269RibbonStartsAt slot ribbon} (cong (at +) (cutWidth ownerRead)) native)
