module DGamma.CP5L3R43GenerationAtCut

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Proof-level generation-only readback after consuming up to the requested number
||| of physical edges. The split lemma uses only exact in-range cuts.
public export
0 l3r43GenerationAtCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 initial, finalState : SystemState name key value world error} ->
  (nameEq : DecEq name) -> Nat -> Nat -> GenerationEnvironment name ->
  Transitions initial finalState -> GenerationEnvironment name
l3r43GenerationAtCut _ Z _ live _ = live
l3r43GenerationAtCut _ (S _) _ live NoTransitions = live
l3r43GenerationAtCut nameEq (S remaining) ordinal live (MoreTransitions edge rest) =
  l3r43GenerationAtCut nameEq remaining (S ordinal)
    (advanceGenerationEnvironment @{nameEq} ordinal (transitionAction edge) live) rest
