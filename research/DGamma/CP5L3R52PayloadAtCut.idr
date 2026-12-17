module DGamma.CP5L3R52PayloadAtCut

import DGamma.Calculus
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked dependent value at a physical append boundary.
public export
0 l3r52PayloadAtCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {provider : name} -> {wanted : key} -> {provided : value wanted} ->
  {first, cut, last : SystemState name key value world error} ->
  (prior : Transitions first cut) -> (following : Transitions cut last) ->
  ProviderValueConstant name key world error value nameEq keyEq provider wanted provided
    (appendTransitions prior following) ->
  providerValueAt @{nameEq} @{keyEq} provider wanted cut = Just provided
l3r52PayloadAtCut NoTransitions NoTransitions (ValueConstantEnd hit) = hit
l3r52PayloadAtCut NoTransitions (MoreTransitions _ _) (ValueConstantStep _ _ hit _) = hit
l3r52PayloadAtCut (MoreTransitions _ rest) following (ValueConstantStep _ _ _ certified) =
  l3r52PayloadAtCut rest following certified
