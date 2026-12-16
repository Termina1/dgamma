module DGamma.R292NonlifePastOpening

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R292DropPhysicalFront

%default total
%unbound_implicits off

||| A nonlife hit measured from the real opening cannot have offset zero.
||| At zero, its physical path ends at this block's checked Begin.
public export
0 r292NonlifePastOpening :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, final : SystemState name key value world error} -> {source : Transitions first final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request source) ->
  (offset : Nat) -> transitionCount (traceBeforeBlock block) + offset = locatedActionOrdinal hit ->
  isLifecycleAction (transitionAction (locatedTransition hit)) = False -> LT Z offset
r292NonlifePastOpening {name} {key} {world} {error} {value} {final} {source} block hit Z at nonlife =
  void (uninhabited (trans (sym nonlife)
    (openingLife (r292DropPhysicalFront (traceBeforeBlock block)
      (MoreTransitions (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block))) Z
      (replace {p = O19PhysicalAt (locatedTransition hit) (transitionCount (traceBeforeBlock block) + Z)}
        (sym (blockDecomposition block))
        (replace {p = \index => O19PhysicalAt (locatedTransition hit) index source} (sym at) (o19LocatedPhysical hit)))))))
  where
    0 openingLife : {a, b : SystemState name key value world error} -> {step : Transition a b} ->
      O19PhysicalAt step Z (MoreTransitions (beginTransition (blockOpening block))
        (appendTransitions (blockBody block) (traceAfterBlock block))) ->
      isLifecycleAction (transitionAction step) = True
    openingLife PhysicalHead = Refl
r292NonlifePastOpening _ _ (S _) _ _ = LTESucc LTEZero
