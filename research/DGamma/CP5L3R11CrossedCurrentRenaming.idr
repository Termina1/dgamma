module DGamma.CP5L3R11CrossedCurrentRenaming

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R11CrossedMapFixesLiveRoots
import DGamma.CP5L3R11CrossedMappedLookups
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The current endpoint field of SameOrchestrationModuloGenerated is
||| attainable at the proposed fixed name map if its registration tree is
||| supplied. No vestigial alternative is needed to build this field, and
||| no component equality is an input to its mapped arms.
public export
0 l3r11CrossedCurrentRenaming : (sideL, sideR : Bool) ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) (snd l3r7SiblingRenamings)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  (current : CurrentEndpointRenaming (the (DecEq Nat) %search) (the (DecEq Void) %search) (snd l3r7SiblingRenamings)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) registered **
    currentNameBijection current = fst l3r7SiblingRenamings)
l3r11CrossedCurrentRenaming sideL sideR registered =
  ( MkCurrentEndpointRenaming (fst l3r7SiblingRenamings)
      (\actor, fiber, found, rooted => fst (l3r11CrossedMapFixesLiveRoots sideL actor fiber found rooted))
      (\actor, fiber, found, rooted => snd (l3r11CrossedMapFixesLiveRoots sideR actor fiber found rooted))
      (\actor, stamp, found => Right (generationForward (snd l3r7SiblingRenamings) stamp **
        (Refl, trans (fst (l3r11CrossedMappedLookups sideL sideR registered actor))
          (cong (map (generationForward (snd l3r7SiblingRenamings))) found))))
      (\actor, stamp, found => Right (generationBackward (snd l3r7SiblingRenamings) stamp **
        (Refl, trans (snd (l3r11CrossedMappedLookups sideL sideR registered actor))
          (cong (map (generationBackward (snd l3r7SiblingRenamings))) found)))) ** Refl)
