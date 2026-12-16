module DGamma.CP5L3R14OutputCertificate

import DGamma.Coeffects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A partial map returns a genuine output at every input and preserves
||| that input up to the exact Equation-55 observable effect relation.
public export
L3R14OutputCertificate : {name, key, world : Type} -> {value : key -> Type} ->
  DecEq key -> PartialEffectMap name key value world -> Type
L3R14OutputCertificate keyEq transform =
  (origin : EffectState name key value world) ->
  (output : EffectState name key value world **
    (transform origin = Just output, EffectStateRelated keyEq output origin))
