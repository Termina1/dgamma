module DGamma.L2R62SplitTotalHead

import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3

%default total
%unbound_implicits off

||| Decompose component totality along the real first transition.
export
0 splitTotalHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {0 first, middle, last : SystemState name key value world error} ->
  {edge : Transition first middle} -> {rest : Transitions middle last} ->
  TraceComponentsTotal ne ke (MoreTransitions edge rest) ->
  (TransitionComponentTotal ne ke edge, TraceComponentsTotal ne ke rest)
splitTotalHead (TraceComponentsTotalStep _ _ local tail) = (local, tail)
