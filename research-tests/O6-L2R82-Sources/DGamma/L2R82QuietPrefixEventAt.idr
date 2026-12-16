module DGamma.L2R82QuietPrefixEventAt

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10PhaseScan
import DGamma.L2R74QuietExtension
import DGamma.L2R81NativePhaseEventsAppend
import DGamma.L2R81NativePhaseEventsLength
import DGamma.L2R82DropBelowAppend

%default total
%unbound_implicits off

||| Read the actual phase event at the same physical release slot in the
||| full native tape and in its unchanged, source-aware prefix.
export
0 quietPrefixEventAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, pivot, final : SystemState name key value world error} ->
  {past : Transitions first pivot} -> {whole : Transitions first final} ->
  (region : QuietExtension ne ke past whole) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  (slot : Nat) -> (0 early : LT slot (transitionCount past)) ->
  head' (drop slot (phaseEvents ne full)) = head' (drop slot (phaseEvents ne base))
quietPrefixEventAt {ne} (MkQuietExtension _ tail Refl _) base full slot early =
  trans (cong (\events => head' (drop slot events)) (nativePhaseEventsAppend ne base tail full))
    (dropBelowAppend (phaseEvents ne base) (phaseEvents ne tail) slot
      (replace {p = LT slot} (sym (nativePhaseEventsLength ne base)) early))
