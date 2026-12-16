module DGamma.CP5L3R61ForwardRespects

import DGamma.Calculus
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5L3R61Stage
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61ForwardTransformation
import DGamma.CP5L3R57IteratorForwardRelated
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r61ForwardRespects :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (keyEq : DecEq key) -> (label : L3R61Forward whole) ->
  EffectPartialMapRespects keyEq (runTraceEffectTransformation (l3r61ForwardTransformation label))
l3r61ForwardRespects keyEq label = l3r57IteratorForwardRelated keyEq (l3r61Stage label)
