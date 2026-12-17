module DGamma.R268ResidueSites

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R239PhysicalTail
import DGamma.R259PhysicalWord
import DGamma.R266CoreHeadSite
import DGamma.R266CoreSites
import DGamma.R266OccursOffset
import DGamma.R268EdgeWord

%default total
%unbound_implicits off

||| Use the complete residual occurrence map, at one physical slot per
||| original edge. This does not yet include any image of a bundle cell.
public export
0 r268ResidueSites : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, bound, initial, final : SystemState name key value world error} ->
  (core : Transitions first bound) -> {tape : Transitions initial final} -> {at : Nat} ->
  R266CoreSites core tape at -> R259PhysicalWord tape at (r268EdgeWord core)
r268ResidueSites NoTransitions sites = R259PhysicalNil
r268ResidueSites {tape} {at} (MoreTransitions edge rest) sites =
  R259PhysicalCons (r266CoreHeadSite sites) (r268ResidueSites rest (MkR266CoreSites tailSite))
  where
    0 tailSite : {before, next : SystemState name key value world error} -> {step : Transition before next} ->
      (occ : OccursIn step rest) -> R239MeasuredSite (transitionAction step) (transitionTag step)
        (S at + r266OccursOffset occ) tape
    tailSite {step} occ = replace {p = \index => R239MeasuredSite (transitionAction step) (transitionTag step) index tape}
      (sym (plusSuccRightSucc at (r266OccursOffset occ))) (readCoreSite sites (OccursLater occ))
