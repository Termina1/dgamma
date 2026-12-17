module DGamma.CP5L3R14ComposeOutputs

import DGamma.Coeffects
import DGamma.Core
import DGamma.CP5L3R14OutputCertificate
import DGamma.Metatheory
import DGamma.Unified
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r14ComposeOutputs : {name, key, world : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (after, before : PartialEffectMap name key value world) ->
  L3R14OutputCertificate keyEq after -> L3R14OutputCertificate keyEq before ->
  L3R14OutputCertificate keyEq (partialCompose after before)
l3r14ComposeOutputs keyEq after before outputAfter outputBefore origin =
  case outputBefore origin of
    (middle ** (beforeRan, middleRelated)) => case outputAfter middle of
      (output ** (afterRan, outputRelated)) =>
        (output ** (rewrite beforeRan in afterRan,
          transitive (EffectStateEquivalence keyEq) outputRelated middleRelated))
