module DGamma.CP5L3R61ForwardTransformation

import DGamma.Calculus
import DGamma.CP5L3R61Stage
import DGamma.CP5L3R61Forward
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Forget the stamp only when evaluating; the word's label retains it.
public export
0 l3r61ForwardTransformation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R61Forward whole) ->
  TraceEffectTransformation name key world error value (forwardActor label) whole
l3r61ForwardTransformation label = TraceGenerator (IteratorForwardGenerator (l3r61Stage label))
