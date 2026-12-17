module DGamma.CP5L3R61PrefixExtent

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R58AdvanceSplit
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61PrefixPlan
import DGamma.CP5L3R60Unload
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the untouched original remainder at the exact certified physical
||| cut. This is not a trace made by interpreting the retained word.
public export
0 l3r61PrefixExtent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {physical : Transitions first cut} ->
  {letters : List (L3R61Forward whole)} ->
  L3R61PrefixPlan nameEq keyEq whole physical letters ->
  (remaining : Transitions cut last ** appendTransitions physical remaining = whole)
l3r61PrefixExtent {whole} (L3R61PrefixStart _ _ _) = (whole ** Refl)
l3r61PrefixExtent (L3R61PrefixFrame _ _ _ {physical} edge remaining split _ _ _) =
  (remaining ** l3r58AdvanceSplit physical edge remaining split)
l3r61PrefixExtent (L3R61PrefixAdvance _ _ _ letter _ _) =
  (afterActionOccurrence (forwardOccurrence letter) **
    l3r58AdvanceSplit (beforeActionOccurrence (forwardOccurrence letter))
      (locatedTransition (forwardOccurrence letter)) (afterActionOccurrence (forwardOccurrence letter))
      (actionOccurrenceDecomposition (forwardOccurrence letter)))
l3r61PrefixExtent (L3R61PrefixClose _ _ _ closing _ _ _ _ _ _) =
  (afterActionOccurrence (unloadAt closing) ** l3r58AdvanceSplit (beforeActionOccurrence (unloadAt closing))
    (locatedTransition (unloadAt closing)) (afterActionOccurrence (unloadAt closing)) (actionOccurrenceDecomposition (unloadAt closing)))
