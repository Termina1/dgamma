module DGamma.R258BundleHeadMember

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258BundleOffset
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Build the production membership witness for the selected block's
||| actual bundle head, at its native absolute coordinate.
public export
0 r258BundleHeadMember :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final, cut, next : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  (core : Transitions (blockStart block) cut) -> ActorLifecycleCore nameEq owner core ->
  (step : Transition cut next) -> (rest : Transitions next (blockEnd block)) ->
  OrderedForcedRootBundle nameEq owner core [] (MoreTransitions step rest) ->
  appendTransitions core (MoreTransitions step rest) = blockBody block ->
  {action : Action name key value world error} -> transitionAction step = action ->
  AttachedBundleOccurrence name key world error value nameEq keyEq tape action
    (transitionCount (appendTransitions (prefixToBlockOpening block) core))
r258BundleHeadMember {owner} {cut} {next} block core grammar step rest ordered split labelled =
  MkAttachedBundleOccurrence owner block cut core grammar (MoreTransitions step rest) ordered split
    (MkLocatedActionOccurrence cut next NoTransitions step rest labelled Refl)
    (transitionCount (appendTransitions (prefixToBlockOpening block) core)) (r258BundleOffset block core)
    (sym (plusZeroRightNeutral (transitionCount (appendTransitions (prefixToBlockOpening block) core))))
    reflexive
    (replace {p = LT (transitionCount (appendTransitions (prefixToBlockOpening block) core))}
      (plusSuccRightSucc (transitionCount (appendTransitions (prefixToBlockOpening block) core)) (transitionCount rest))
      (LTESucc (lteAddRight (transitionCount (appendTransitions (prefixToBlockOpening block) core)))))
