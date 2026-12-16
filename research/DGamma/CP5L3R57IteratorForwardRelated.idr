module DGamma.CP5L3R57IteratorForwardRelated

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5L3R57StageDataForwardRelated
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Forward-map respect for the exact Equation-54 iterator generator.
||| The relation dictionary need not be the stage's evaluator dictionary.
public export
0 l3r57IteratorForwardRelated :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} -> {actor : name} ->
  (keyEq : DecEq key) -> (stage : IteratorStage name key world error value actor whole) ->
  EffectPartialMapRespects keyEq (runTraceEffectTransformation (TraceGenerator (IteratorForwardGenerator stage)))
l3r57IteratorForwardRelated keyEq
    (StageFromAdvance stageNameEq stageKeyEq actor _ _ _ fiber _ _ _ view _ step rest _) =
  l3r57StageDataForwardRelated stageNameEq stageKeyEq keyEq actor fiber view step rest
