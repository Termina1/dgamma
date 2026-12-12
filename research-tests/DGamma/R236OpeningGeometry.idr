module DGamma.R236OpeningGeometry

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19GridCertificationSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R236NativeTape
import DGamma.R236ReselectionGeometry
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The opening-inclusive prefix extends the actual earlier prefix by one.
export
0 r236OpeningCount :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
  (window : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner run) ->
  transitionCount (prefixToBlockOpening window) = S (transitionCount (traceBeforeBlock window))
r236OpeningCount window =
  trans (r236NativeAppendCount (traceBeforeBlock window) (MoreTransitions (beginTransition (blockOpening window)) NoTransitions))
    (trans (sym (plusSuccRightSucc (transitionCount (traceBeforeBlock window)) 0))
      (cong S (plusZeroRightNeutral (transitionCount (traceBeforeBlock window)))))
