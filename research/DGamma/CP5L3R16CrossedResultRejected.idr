module DGamma.CP5L3R16CrossedResultRejected

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R11CrossedFixedTargetRejected
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Inspect the result's own registration tree. No equality to the input's
||| registration tree is assumed; only the current map is transported.
public export
0 l3r16CrossedResultRejected : (sideL, sideR : Bool) ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {generationMap : RegistrationGenerationBijection Nat} ->
  {currentMap : NameBijection Nat} ->
  currentMap = fst l3r7SiblingRenamings ->
  ConfluenceResult Nat Void Unit Void (const Unit) protocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL)))
    (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) generationMap currentMap -> Void
l3r16CrossedResultRejected sideL sideR Refl result =
  l3r11CrossedFixedTargetRejected sideL sideR
    (finalRegistrationCorrespondence result) (finalEndpointsEquivalent result)
