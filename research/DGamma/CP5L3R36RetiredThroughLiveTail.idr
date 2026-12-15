module DGamma.CP5L3R36RetiredThroughLiveTail

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R36ResidentKeepsRetired
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow True through every actual lookup of this checked suffix. The
||| endpoint lookup is not a proxy for uninterrupted residence.
public export
0 l3r36RetiredThroughLiveTail :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, end : SystemState name key value world error} -> {tape : Transitions first end} ->
  (actor : name) -> AlignedTransitions name key world error value nameEq keyEq tape ->
  L3R17LiveTail nameEq actor tape ->
  (prior, finalCell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry first) = Just prior ->
  lookupFiber @{nameEq} actor (registry end) = Just finalCell ->
  retired prior = True -> retired finalCell = True
l3r36RetiredThroughLiveTail actor AlignedEnd L3R17LiveEnd prior finalCell atStart atEnd retiredBefore =
  trans (cong retired (justInjective (trans (sym atEnd) atStart))) retiredBefore
l3r36RetiredThroughLiveTail {nameEq} {keyEq} {first} actor
  (AlignedStep {middle} action tag checked _ alignedTail)
  (L3R17LiveStep _ _ next nextFound presentLater) prior finalCell atStart atEnd retiredBefore =
    l3r36RetiredThroughLiveTail actor alignedTail presentLater next finalCell nextFound atEnd
      (l3r36ResidentKeepsRetired nameEq actor (actionOwner action) (registry first) (registry middle)
        (systemRegistryUpdate (applyActionLocalUpdate nameEq keyEq action first middle tag
          (checkedActionProjects nameEq keyEq action first middle tag checked)))
        prior next atStart nextFound retiredBefore)
