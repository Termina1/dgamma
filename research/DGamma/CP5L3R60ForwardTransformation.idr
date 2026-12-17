module DGamma.CP5L3R60ForwardTransformation

import DGamma.Calculus
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R60Forward
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Forget the stamp only when evaluating; the word's label retains it.
public export
0 l3r60ForwardTransformation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R60Forward whole) ->
  TraceEffectTransformation name key world error value (forwardActor label) whole
l3r60ForwardTransformation label = TraceGenerator (IteratorForwardGenerator (l3r48IteratorStageAtYield (forwardYield label)))
