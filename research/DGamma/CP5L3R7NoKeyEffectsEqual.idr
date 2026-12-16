module DGamma.CP5L3R7NoKeyEffectsEqual

import DGamma.Coeffects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| For Void keys and Unit ambient, equality of observable effects holds at
||| arbitrary transformation origins, not only in the two finite trajectories.
export
0 l3r7NoKeyEffectsEqual : (keyEq : DecEq Void) ->
  (left, right : EffectState Nat Void (const Unit) Unit) -> EffectStateRelated keyEq left right
l3r7NoKeyEffectsEqual keyEq (MkEffectState () before) (MkEffectState () after) =
  MkEffectStateRelated Refl (\actor => trans (emptyEntries (before actor)) (sym (emptyEntries (after actor))))
  where
    0 emptyEntries : (row : CoeffectContext Void (const Unit)) -> bindings row = []
    emptyEntries (MkCoeffectContext [] _) = Refl
    emptyEntries (MkCoeffectContext (Bind key _ :: _) _) = absurd key
