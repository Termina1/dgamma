module DGamma.R292FirstUnspentCore

import Data.List
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R278ExactOccurrenceSplit
import DGamma.R286OpenOffsetBound
import DGamma.R288OriginalPaperAt
import DGamma.R291CoreCapAtStop
import DGamma.R292MeasuredCoreIncidence
import DGamma.R292NonlifePastOpening

%default total
%unbound_implicits off

||| Localize the original nonlife hit at the first unspent position of the
||| serial roster. The forcing release can cap this position without
||| being the hit at that position. The opening-inclusive rank is S slot.
public export
0 r292FirstUnspentCore :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {owner : name} ->
  {first, final : SystemState name key value world error} -> {source : Transitions first final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  {cut : SystemState name key value world error} ->
  (core : Transitions (blockStart block) cut) -> (attached : Transitions cut (blockEnd block)) ->
  appendTransitions core attached = blockBody block ->
  OrderedForcedRootBundle nameEq owner core [] attached ->
  (spent, unused : Nat) -> spent + S unused = actorBlockTransitionCount block ->
  All (R288OriginalPaperAt block) (iterateN spent S (transitionCount (traceBeforeBlock block))) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request source) ->
  transitionCount (traceBeforeBlock block) + spent = locatedActionOrdinal hit ->
  isLifecycleAction (transitionAction (locatedTransition hit)) = False ->
  (slot : Nat ** (S slot = spent, LT slot (transitionCount core),
    transitionCount (traceBeforeBlock block) + S slot = locatedActionOrdinal hit,
    (member : OccursIn (locatedTransition hit) core **
      transitionCount (DPair.fst (r278ExactOccurrenceSplit (locatedTransition hit) core member)) = slot)))
r292FirstUnspentCore _ _ block _ _ _ _ _ Z _ _ _ hit at nonlife =
  void (uninhabited (r292NonlifePastOpening block hit Z at nonlife))
r292FirstUnspentCore nameEq keyEq block aligned core attached exact ordered (S slot) unused charged roster hit at nonlife =
  case r291CoreCapAtStop nameEq keyEq block aligned core attached exact ordered (S slot) roster
      (r286OpenOffsetBound (S slot) unused (actorBlockTransitionCount block) charged) of
    LTESucc inside => (slot ** (Refl, inside, at,
      r292MeasuredCoreIncidence block core attached exact hit slot inside at))
