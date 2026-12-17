module DGamma.CP5L3R61ForwardPhysical

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61ImageFrame
import DGamma.CP5L3R61Outcome
import DGamma.CP5L3R61Stage
import DGamma.CP5L3R57ForwardFromYield
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61ForwardTransformation
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked move's real input and bridge its generated image to
||| the real target, without identifying the two proof-distinct states.
public export
0 l3r61ForwardPhysical :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R61Forward whole) ->
  (image : EffectState name key value world **
    (runTraceEffectTransformation (l3r61ForwardTransformation label)
       (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label))) = Just image,
     EffectStateRelated (forwardKeyEq label) image
       (projectEffectState @{forwardNameEq label} (actionAfterState (forwardOccurrence label)))))
l3r61ForwardPhysical label =
  (_ ** (l3r57ForwardFromYield (l3r61Stage label) (l3r61Outcome label), l3r61ImageFrame label))
