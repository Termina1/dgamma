module DGamma.L2R93FactsGiveProductionScreen

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R32ProductionCut
import DGamma.L2R93ProductionScreenFacts

%default total
%unbound_implicits off

||| Consumers of the spine get the real CP3 scanner, not a surrogate test.
export
0 factsGiveProductionScreen : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (moving : Component key value world error) ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  (0 facts : ProductionScreenFacts ne ke moving tape) ->
  DGamma.CP3.rootCutCompatible name key world error value ne ke moving 0 (productionTape tape) = True
factsGiveProductionScreen ne ke moving (ScreenEnd allowed) = allowed
factsGiveProductionScreen ne ke moving (ScreenStep {edge = Fired _ _ _ _ _} allowed internal later) =
  rewrite allowed in rewrite internal in factsGiveProductionScreen ne ke moving later
