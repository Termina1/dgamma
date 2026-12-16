module DGamma.L2R109OriginalSuffixGrammar

import DGamma.Calculus
import DGamma.L2R109SuffixRequest

%default total
%unbound_implicits off

||| Positive syntax of the actual original continuation. Each cell has
||| the exact edge and the exact native request classification of that edge.
public export
data OriginalSuffixGrammar : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} ->
  (0 original : Transitions a z) -> Type where
  GrammarEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a : SystemState name key value world error} ->
    OriginalSuffixGrammar (NoTransitions {state = a})
  GrammarStep : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, b, z : SystemState name key value world error} ->
    (edge : Transition a b) -> {0 tail : Transitions b z} ->
    SuffixRequest (transitionAction edge) (transitionTag edge) -> OriginalSuffixGrammar tail ->
    OriginalSuffixGrammar (MoreTransitions edge tail)
