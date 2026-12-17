module DGamma.CP5L3R60RunTransport

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5L3R51DefinedAgainstJust
import DGamma.CP5L3R60Forward
import DGamma.CP5L3R60ForwardRespects
import DGamma.CP5L3R60ForwardTransformation
import DGamma.CP5L3R60Run
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Rewrite the input observationally, preserving the *literal word* and
||| producing all fresh run equations; no injectivity of maps is used.
public export
0 l3r60RunTransport :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (keyEq : DecEq key) -> {letters : List (L3R60Forward whole)} ->
  {fresh, source, target : EffectState name key value world} ->
  EffectStateRelated keyEq fresh source -> L3R60Run whole letters source target ->
  (image : EffectState name key value world **
    (L3R60Run whole letters fresh image, EffectStateRelated keyEq image target))
l3r60RunTransport keyEq {fresh} related L3R60Nil = (fresh ** (L3R60Nil, related))
l3r60RunTransport {name} {key} {world} {value} keyEq {fresh} {source} related (L3R60Cons label ran tail) =
  case l3r51DefinedAgainstJust
    (replace {p = \seen => PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
      (runTraceEffectTransformation (l3r60ForwardTransformation label) fresh) seen}
      ran (l3r60ForwardRespects keyEq label fresh source related)) of
    (middle ** (newRan, nextRelated)) => case l3r60RunTransport keyEq nextRelated tail of
      (image ** (shifted, targetRelated)) => (image ** (L3R60Cons label newRan shifted, targetRelated))
