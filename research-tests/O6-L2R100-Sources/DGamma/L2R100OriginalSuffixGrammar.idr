module DGamma.L2R100OriginalSuffixGrammar

import DGamma.Calculus
import DGamma.L2R100SuffixRequest

%default total
%unbound_implicits off

||| Positive syntax of the actual original continuation. Each cell has
||| the exact edge and the exact native request classification of that edge.
public export
data OriginalSuffixGrammar : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (0 original : Transitions a z) -> Type where
  GrammarEnd : {0 a : SystemState Nat Bool (\_ => Unit) Unit String} ->
    OriginalSuffixGrammar (NoTransitions {state = a})
  GrammarStep : {0 a, b, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    (edge : Transition a b) -> {0 tail : Transitions b z} ->
    SuffixRequest (transitionAction edge) (transitionTag edge) -> OriginalSuffixGrammar tail ->
    OriginalSuffixGrammar (MoreTransitions edge tail)
