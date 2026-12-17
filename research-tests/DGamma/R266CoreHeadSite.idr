module DGamma.R266CoreHeadSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R266CoreSites
import DGamma.R266OccursOffset
import Data.Nat

%default total
%unbound_implicits off

||| Take exactly the first physical slot of the current source core.
public export
0 r266CoreHeadSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, next, bound, initial, final : SystemState name key value world error} ->
  {edge : Transition first next} -> {rest : Transitions next bound} ->
  {tape : Transitions initial final} -> {start : Nat} ->
  R266CoreSites (MoreTransitions edge rest) tape start ->
  R239MeasuredSite (transitionAction edge) (transitionTag edge) start tape
r266CoreHeadSite {edge} {tape} {start} sites =
  replace {p = \at => R239MeasuredSite (transitionAction edge) (transitionTag edge) at tape}
    (plusZeroRightNeutral start) (readCoreSite sites OccursHere)
