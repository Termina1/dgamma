module DGamma.L2R109OriginalSuffixRefusal

import DGamma.Calculus
import DGamma.L2R109SuffixRequest

%default total
%unbound_implicits off

||| First unsupported original request, retaining all earlier positively
||| classified original cells. None of these cells was replayed.
public export
data OriginalSuffixRefusal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} ->
  (0 original : Transitions a z) -> Type where
  OutsideGrammar : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, b, z : SystemState name key value world error} ->
    (edge : Transition a b) -> (tail : Transitions b z) ->
    (0 outside : Not (SuffixRequest (transitionAction edge) (transitionTag edge))) ->
    OriginalSuffixRefusal (MoreTransitions edge tail)
  AfterAdmitted : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, b, z : SystemState name key value world error} ->
    (edge : Transition a b) -> {0 tail : Transitions b z} ->
    SuffixRequest (transitionAction edge) (transitionTag edge) -> OriginalSuffixRefusal tail ->
    OriginalSuffixRefusal (MoreTransitions edge tail)
