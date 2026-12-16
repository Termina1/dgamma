module DGamma.R292MeasuredCoreIncidence

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R236ReselectionGeometry
import DGamma.R278ExactOccurrenceSplit
import DGamma.R290SplitMemberPosition
import DGamma.R292DropPhysicalFront
import DGamma.R292RankedFrontMember

%default total
%unbound_implicits off

||| Localize the input hit's own physical path through the original split.
||| The scalar is the width of R290's actual member split, not merely a
||| width attached to an arbitrary membership of the same edge value.
public export
0 r292MeasuredCoreIncidence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, final : SystemState name key value world error} -> {source : Transitions first final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  {cut : SystemState name key value world error} ->
  (core : Transitions (blockStart block) cut) -> (attached : Transitions cut (blockEnd block)) ->
  appendTransitions core attached = blockBody block ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request source) ->
  (slot : Nat) -> LT slot (transitionCount core) ->
  transitionCount (traceBeforeBlock block) + S slot = locatedActionOrdinal hit ->
  (member : OccursIn (locatedTransition hit) core **
    transitionCount (DPair.fst (r278ExactOccurrenceSplit (locatedTransition hit) core member)) = slot)
r292MeasuredCoreIncidence block core attached exact hit slot inside at =
  case r292RankedFrontMember core (appendTransitions attached (traceAfterBlock block)) slot inside
      (r292DropPhysicalFront (prefixToBlockOpening block)
        (appendTransitions core (appendTransitions attached (traceAfterBlock block))) slot physical) of
    (member ** rank) => (member ** trans (r290SplitMemberPosition core member) rank)
  where
    0 measured : transitionCount (prefixToBlockOpening block) + slot = locatedActionOrdinal hit
    measured = trans (cong (+ slot) (transitionPrefixLength (traceBeforeBlock block) (beginTransition (blockOpening block))))
      (trans (plusSuccRightSucc (transitionCount (traceBeforeBlock block)) slot) at)

    0 split : appendTransitions (prefixToBlockOpening block)
      (appendTransitions core (appendTransitions attached (traceAfterBlock block))) = source
    split = trans (cong (appendTransitions (prefixToBlockOpening block))
      (trans (sym (appendTransitionsAssociative core attached (traceAfterBlock block)))
        (cong (\segment => appendTransitions segment (traceAfterBlock block)) exact))) (r236LocatedNativeSplit block)

    0 physical : O19PhysicalAt (locatedTransition hit) (transitionCount (prefixToBlockOpening block) + slot)
      (appendTransitions (prefixToBlockOpening block) (appendTransitions core (appendTransitions attached (traceAfterBlock block))))
    physical = replace {p = O19PhysicalAt (locatedTransition hit) (transitionCount (prefixToBlockOpening block) + slot)}
      (sym split) (replace {p = \index => O19PhysicalAt (locatedTransition hit) index source} (sym measured) (o19LocatedPhysical hit))
