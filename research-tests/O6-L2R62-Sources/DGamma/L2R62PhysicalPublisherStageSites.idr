module DGamma.L2R62PhysicalPublisherStageSites

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R62ThreePhysicalPairs

%default total
%unbound_implicits off

||| Carry both actual Finish edges of the leading and trailing pairs
||| through their full prefix. These sites retain the checked rule tag.
export
0 physicalPublisherStageSites : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {a, b, c : name} ->
  {0 first, cut, end : SystemState name key value world error} -> {0 tail : Transitions cut end} ->
  (past : Transitions first cut) -> (pairs : ThreePhysicalPairs ne ke a b c tail) ->
  (OccursIn (Fired {before = firstOpen pairs} {afterState = firstFinish pairs} ne ke
    (LAdvance a) LFinishTag (firstFinishChecked pairs)) (appendTransitions past tail),
   OccursIn (Fired {before = thirdOpen pairs} {afterState = end} ne ke
    (LAdvance c) LFinishTag (thirdFinishChecked pairs)) (appendTransitions past tail))
physicalPublisherStageSites {cut} {ne} {ke} {a} {c} {end} past pairs =
  replace {p = both} (sym (allPhysical pairs)) (liftAt past (OccursLater OccursHere),
    liftAt past (OccursLater (OccursLater (OccursLater (OccursLater (OccursLater OccursHere))))))
  where
    0 both : Transitions cut end -> Type
    both segment =
      (OccursIn (Fired {before = firstOpen pairs} {afterState = firstFinish pairs} ne ke
        (LAdvance a) LFinishTag (firstFinishChecked pairs)) (appendTransitions past segment),
       OccursIn (Fired {before = thirdOpen pairs} {afterState = end} ne ke
        (LAdvance c) LFinishTag (thirdFinishChecked pairs)) (appendTransitions past segment))

    0 liftAt : {0 i, m, f, u, v : SystemState name key value world error} ->
      (leading : Transitions i m) -> {0 routed : Transitions m f} ->
      {0 occurrence : Transition u v} -> OccursIn occurrence routed -> OccursIn occurrence (appendTransitions leading routed)
    liftAt NoTransitions hit = hit
    liftAt (MoreTransitions _ rest) hit = OccursLater (liftAt rest hit)
