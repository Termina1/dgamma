module DGamma.CP5L3R60ForwardPhysical

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48IteratorOutcomeAtOrigin
import DGamma.CP5L3R48IteratorStageAtYield
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R57ForwardFromYield
import DGamma.CP5L3R57NativeYieldFrame
import DGamma.CP5L3R60Forward
import DGamma.CP5L3R60ForwardTransformation
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked move's real input and bridge its generated image to
||| the real target, without identifying the two proof-distinct states.
public export
0 l3r60ForwardPhysical :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (keyEq : DecEq key) -> (label : L3R60Forward whole) ->
  (image : EffectState name key value world **
    (runTraceEffectTransformation (l3r60ForwardTransformation label)
       (projectEffectState @{forwardNameEq label} (actionBeforeState (atYieldOccurrence (forwardYield label)))) = Just image,
     EffectStateRelated keyEq image
       (projectEffectState @{forwardNameEq label} (actionAfterState (atYieldOccurrence (forwardYield label))))))
l3r60ForwardPhysical keyEq label =
  case l3r57NativeYieldFrame (atYieldNative (forwardYield label)) of
    MkEffectStateRelated ambient rows =>
      (_ ** (l3r57ForwardFromYield (l3r48IteratorStageAtYield (forwardYield label))
        (l3r48IteratorOutcomeAtOrigin (forwardYield label)), MkEffectStateRelated ambient rows))
