module DGamma.L2R100OriginalSuffixRefusal

import DGamma.Calculus
import DGamma.L2R100SuffixRequest

%default total
%unbound_implicits off

||| First unsupported original request, retaining all earlier positively
||| classified original cells. None of these cells was replayed.
public export
data OriginalSuffixRefusal : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (0 original : Transitions a z) -> Type where
  OutsideGrammar : {0 a, b, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    (edge : Transition a b) -> (tail : Transitions b z) ->
    (0 outside : Not (SuffixRequest (transitionAction edge) (transitionTag edge))) ->
    OriginalSuffixRefusal (MoreTransitions edge tail)
  AfterAdmitted : {0 a, b, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    (edge : Transition a b) -> {0 tail : Transitions b z} ->
    SuffixRequest (transitionAction edge) (transitionTag edge) -> OriginalSuffixRefusal tail ->
    OriginalSuffixRefusal (MoreTransitions edge tail)
