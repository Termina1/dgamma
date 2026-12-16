module DGamma.CP5L3R10LiftLocatedGenerator

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R10LocatedHasEdge
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Make the actual forward generator of a located edge and expose its exact
||| map, using the native callback and dictionaries from that edge.
public export
0 l3r10LiftLocatedGenerator :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {tape : Transitions first end} ->
  {action : Action name key value world error} ->
  (actor : name) -> (occurrence : LocatedActionOccurrence action tape) ->
  (0 owner : actionOwner action = actor) ->
  (generator : TraceEffectGenerator name key world error value actor tape **
    (state : EffectState name key value world) ->
    traceGeneratorMap generator state = partialEffectMap (locatedTransition occurrence) state)
l3r10LiftLocatedGenerator actor
  (MkLocatedActionOccurrence sourceCut targetCut earlier (Fired nameEq keyEq native tag checked) later actionExact split) owner =
  (ActualForwardGenerator sourceCut targetCut nameEq keyEq native tag checked
    (l3r10LocatedHasEdge (MkLocatedActionOccurrence sourceCut targetCut earlier
      (Fired nameEq keyEq native tag checked) later actionExact split))
    (trans (cong actionOwner actionExact) owner) ** \_ => Refl)
