module DGamma.CP5L3R14OutputsCommute

import DGamma.Coeffects
import DGamma.Core
import DGamma.CP5L3R14ComposeOutputs
import DGamma.CP5L3R14OutputCertificate
import DGamma.Metatheory
import DGamma.Unified
import Decidable.Equality

%default total
%unbound_implicits off

||| Both composites really run, and agree through their common origin.
||| No equality of the runtime table functions is asserted.
public export
0 l3r14OutputsCommute : {name, key, world : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (left, right : PartialEffectMap name key value world) ->
  L3R14OutputCertificate keyEq left -> L3R14OutputCertificate keyEq right ->
  PartialCommute (EffectStateEquivalence keyEq) left right
l3r14OutputsCommute keyEq left right leftOutput rightOutput origin =
  case l3r14ComposeOutputs keyEq left right leftOutput rightOutput origin of
    (one ** (firstRan, firstRelated)) =>
      case l3r14ComposeOutputs keyEq right left rightOutput leftOutput origin of
        (two ** (secondRan, secondRelated)) => rewrite firstRan in rewrite secondRan in
          PartialDefined (transitive (EffectStateEquivalence keyEq) firstRelated
            (symmetric (EffectStateEquivalence keyEq) secondRelated))
