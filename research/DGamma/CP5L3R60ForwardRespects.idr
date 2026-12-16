module DGamma.CP5L3R60ForwardRespects

import DGamma.Calculus
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R60Forward
import DGamma.CP5L3R60ForwardTransformation
import DGamma.CP5L3R57IteratorForwardRelated
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r60ForwardRespects :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (keyEq : DecEq key) -> (label : L3R60Forward whole) ->
  EffectPartialMapRespects keyEq (runTraceEffectTransformation (l3r60ForwardTransformation label))
l3r60ForwardRespects keyEq label = l3r57IteratorForwardRelated keyEq (l3r48IteratorStageAtYield (forwardYield label))
