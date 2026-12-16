module DGamma.CP5L3R43ScanCutReadback

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R43GenerationAtCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Running exactly to a prefix boundary returns the prefix scan's live
||| environment, independently of the remaining tape.
public export
0 l3r43ScanCutReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, middle, finalState : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {start, stop : Nat} -> {incoming, outgoing : GenerationEnvironment name} ->
  {prior : Transitions initial middle} -> (rest : Transitions middle finalState) ->
  GenerationTraceScan nameEq start incoming prior stop outgoing ->
  l3r43GenerationAtCut nameEq (transitionCount prior) start incoming (appendTransitions prior rest) = outgoing
l3r43ScanCutReadback rest GenerationTraceScanEnd = Refl
l3r43ScanCutReadback rest (GenerationTraceScanStep _ _ tail) = l3r43ScanCutReadback rest tail
