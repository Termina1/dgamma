module DGamma.CP5L3R50AnchorStepAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R50AnchorLocalInput
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Compare the literal step's exact result, including its returned closure.
||| The two resolutions retain their own views and the inputs their own
||| actor rows; no equality of whole anchor states is required.
public export
0 l3r50AnchorStepAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {deps : List key} -> {provision : CoeffectSpec key} ->
  (keyEq : DecEq key) -> (step : StepEffect key value world error deps provision) ->
  (leftActor, rightActor : name) -> (leftView, rightView : View name deps) ->
  (left, right : EffectState name key value world) ->
  resolveEffectValues @{keyEq} deps leftView left = resolveEffectValues @{keyEq} deps rightView right ->
  l3r50AnchorLocalInput keyEq provision leftActor left = l3r50AnchorLocalInput keyEq provision rightActor right ->
  map (\cap => runStepEffect step cap (l3r50AnchorLocalInput keyEq provision leftActor left))
    (resolveEffectValues @{keyEq} deps leftView left) =
  map (\cap => runStepEffect step cap (l3r50AnchorLocalInput keyEq provision rightActor right))
    (resolveEffectValues @{keyEq} deps rightView right)
l3r50AnchorStepAgreement {deps} {provision} keyEq step leftActor rightActor leftView rightView left right capabilitySame inputSame =
  trans (cong (map (\cap => runStepEffect step cap (l3r50AnchorLocalInput keyEq provision leftActor left))) capabilitySame)
    (cong (\local => map (\cap => runStepEffect step cap local) (resolveEffectValues @{keyEq} deps rightView right)) inputSame)
