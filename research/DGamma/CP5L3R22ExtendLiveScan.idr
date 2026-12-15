module DGamma.CP5L3R22ExtendLiveScan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Move one actual edge from a suffix into a physical prefix. Its native
||| live-environment scan, physical ordinal, and tape equality move together.
public export
0 l3r22ExtendLiveScan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} ->
  {initial, current, middle, finalState : SystemState name key value world error} ->
  {ordinal, site : Nat} -> {live, currentLive : GenerationEnvironment name} ->
  (prior : Transitions initial current) ->
  GenerationTraceScan nameEq ordinal live prior site currentLive ->
  (edge : Transition current middle) -> (rest : Transitions middle finalState) ->
  (extended : Transitions initial middle **
    ( appendTransitions extended rest = appendTransitions prior (MoreTransitions edge rest),
      transitionCount extended = S (transitionCount prior),
      GenerationTraceScan nameEq ordinal live extended (S site)
        (advanceGenerationEnvironment @{nameEq} site (transitionAction edge) currentLive) ))
l3r22ExtendLiveScan NoTransitions GenerationTraceScanEnd edge rest =
  (MoreTransitions edge NoTransitions **
    (Refl, Refl, GenerationTraceScanStep edge NoTransitions GenerationTraceScanEnd))
l3r22ExtendLiveScan (MoreTransitions _ _) (GenerationTraceScanStep headEdge prefixTail scan) edge rest =
  case l3r22ExtendLiveScan prefixTail scan edge rest of
    (extended ** (same, count, liveScan)) =>
      (MoreTransitions headEdge extended **
        (cong (MoreTransitions headEdge) same, cong S count,
         GenerationTraceScanStep headEdge extended liveScan))
