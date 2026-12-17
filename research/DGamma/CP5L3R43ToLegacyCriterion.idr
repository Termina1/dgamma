module DGamma.CP5L3R43ToLegacyCriterion

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R40RetireAtStamp
import DGamma.CP5L3R41GeneratedStaticCriterion
import DGamma.CP5L3R43BothClosingEquation
import DGamma.CP5L3R43FromLegacyRetire
import DGamma.CP5L3R43PortableStaticCriterion
import DGamma.CP5L3R43RetireAtStamp
import DGamma.CP5L3R43ToLegacyRetire
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Recover the old criterion at the same two births. For any supplied
||| exact both-closing case, the uniform equation gives its historical one.
public export
0 l3r43ToLegacyCriterion :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} -> {actorL, actorR : name} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  L3R43PortableStaticCriterion inputs actorL actorR -> L3R41GeneratedStaticCriterion inputs actorL actorR
l3r43ToLegacyCriterion {nameEq} {tapeR} inputs alignedL alignedR portable =
  MkL3R41GeneratedStaticCriterion (literalBirthComponent portable) (birthParentL portable) (birthParentR portable)
    (nativeBirthL portable) (nativeBirthR portable) (nativeCurrentL portable) (nativeCurrentR portable) (nativeChildImage portable)
    (\closing => snd (l3r43BothClosingEquation alignedL alignedR (nativeBirthL portable) (nativeBirthR portable)
      (parentReadL portable) (parentReadR portable) closing) (nativeParentImage portable))
    (\left => l3r43ToLegacyRetire (replace {p = \stamp => L3R43RetireAtStamp nameEq tapeR stamp} (sym (nativeChildImage portable))
      (nativeRetireForward portable (l3r43FromLegacyRetire left))))
    (\right => l3r43ToLegacyRetire (nativeRetireBackward portable
      (replace {p = \stamp => L3R43RetireAtStamp nameEq tapeR stamp} (nativeChildImage portable) (l3r43FromLegacyRetire right))))
