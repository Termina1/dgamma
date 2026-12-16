module DGamma.CP5L3R61RunTransport

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5L3R51DefinedAgainstJust
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61ForwardRespects
import DGamma.CP5L3R61ForwardTransformation
import DGamma.CP5L3R61Run
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Rewrite the input observationally, preserving the *literal word* and
||| producing all fresh run equations; no injectivity of maps is used.
public export
0 l3r61RunTransport :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (keyEq : DecEq key) -> {letters : List (L3R61Forward whole)} ->
  {fresh, source, target : EffectState name key value world} ->
  EffectStateRelated keyEq fresh source -> L3R61Run whole letters source target ->
  (image : EffectState name key value world **
    (L3R61Run whole letters fresh image, EffectStateRelated keyEq image target))
l3r61RunTransport keyEq {fresh} related L3R61Nil = (fresh ** (L3R61Nil, related))
l3r61RunTransport {name} {key} {world} {value} keyEq {fresh} {source} related (L3R61Cons label ran tail) =
  case l3r51DefinedAgainstJust
    (replace {p = \seen => PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
      (runTraceEffectTransformation (l3r61ForwardTransformation label) fresh) seen}
      ran (l3r61ForwardRespects keyEq label fresh source related)) of
    (middle ** (newRan, nextRelated)) => case l3r61RunTransport keyEq nextRelated tail of
      (image ** (shifted, targetRelated)) => (image ** (L3R61Cons label newRan shifted, targetRelated))
