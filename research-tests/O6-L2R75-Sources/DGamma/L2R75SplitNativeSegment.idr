module DGamma.L2R75SplitNativeSegment

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R75NativeSegmentCut

%default total
%unbound_implicits off

||| Follow the real availability sources. The erased bound excludes only
||| overrun; no action, state, split equation or trail comes from the bound.
export
splitNativeSegment : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} -> (run : Transitions first last) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (offset : Nat) -> (0 bounded : LTE offset (transitionCount run)) -> NativeSegmentCut run offset
splitNativeSegment NoTransitions (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) Z _ =
  MkNativeSegmentCut state NoTransitions NoTransitions (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) Refl Refl
splitNativeSegment (MoreTransitions edge later) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep state _ _ trail) Z _ =
  MkNativeSegmentCut state NoTransitions (MoreTransitions edge later) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep state edge later trail) Refl Refl
splitNativeSegment (MoreTransitions _ later) (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep state edge _ trail) (S offset) (LTESucc bound) =
  case splitNativeSegment later trail offset bound of
    MkNativeSegmentCut cut left right leftTrail rightTrail exact count =>
      MkNativeSegmentCut cut (MoreTransitions edge left) right
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep state edge left leftTrail) rightTrail
        (cong (MoreTransitions edge) exact) (cong S count)
